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
def q11EdgeS002G009082P00U : Rat := ((673283821200389256111 : Rat) / 313977208394829445000)
def q11EdgeS002G009082P00LogArgument : Rat := ((455731925309986820537585464226719950844321 : Rat) / 98581687391410157710469410639008025000000)
def q11EdgeS002G009082P00AtanArgument : Rat := ((673283821200389256111 : Rat) / 49201843662500000000)
theorem q11EdgeS002G009082P00U_exact : q11EdgeS002G009082X - pinnedEdge 0 = q11EdgeS002G009082P00U := by
  have hBridge1 : q11EdgeS002G009082X = N3.frac (751778123299096617361) (313977208394829445000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751778123299096617361 : Int) * 32 - (8 : Int) * 313977208394829445000) * (313977208394829445000 : Int) = (673283821200389256111 : Int) * 313977208394829445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G009082X - pinnedEdge 0) = N3.frac (673283821200389256111) (313977208394829445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G009082P00U = N3.frac (673283821200389256111) (313977208394829445000) := rfl
  have hInt9 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (673283821200389256111 : Int) * 313977208394829445000 = (673283821200389256111 : Int) * 313977208394829445000 := rfl
  have hBridge12 : (q11EdgeS002G009082X - pinnedEdge 0) = q11EdgeS002G009082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G009082P00LogArgument_exact : q11EdgeS002G009082P00U ^ 2 + q11EdgeS002G009082Y ^ 2 = q11EdgeS002G009082P00LogArgument := by
  have hBridge1 : q11EdgeS002G009082P00U = N3.frac (673283821200389256111) (313977208394829445000) := rfl
  have hInt2 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (673283821200389256111 : Int) * (673283821200389256111 : Int) * (98581687391410157710469410639008025000000 : Int) = (453311103890197729123679214226719950844321 : Int) * 313977208394829445000 * 313977208394829445000 := rfl
  have hBridge6 : (q11EdgeS002G009082P00U * q11EdgeS002G009082P00U) = N3.frac (453311103890197729123679214226719950844321) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P00U ^ 2) = (q11EdgeS002G009082P00U * q11EdgeS002G009082P00U) := pow_two q11EdgeS002G009082P00U
  have hBridge8 : (q11EdgeS002G009082P00U ^ 2) = N3.frac (453311103890197729123679214226719950844321) (98581687391410157710469410639008025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((453311103890197729123679214226719950844321 : Int) * 3943267495656406308418776425560321 + (96832856791563656556250000000000 : Int) * 98581687391410157710469410639008025000000) * (98581687391410157710469410639008025000000 : Int) = (455731925309986820537585464226719950844321 : Int) * 98581687391410157710469410639008025000000 * 3943267495656406308418776425560321 := rfl
  have hBridge21 : ((q11EdgeS002G009082P00U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = N3.frac (455731925309986820537585464226719950844321) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G009082P00LogArgument = N3.frac (455731925309986820537585464226719950844321) (98581687391410157710469410639008025000000) := rfl
  have hInt23 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (455731925309986820537585464226719950844321 : Int) * 98581687391410157710469410639008025000000 = (455731925309986820537585464226719950844321 : Int) * 98581687391410157710469410639008025000000 := rfl
  have hBridge26 : ((q11EdgeS002G009082P00U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = q11EdgeS002G009082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G009082P00AtanArgument_exact : q11EdgeS002G009082P00U / q11EdgeS002G009082Y = q11EdgeS002G009082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G009082P00U = N3.frac (673283821200389256111) (313977208394829445000) := rfl
  have hBridge2 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9840368732500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (673283821200389256111 : Int) * 62795441678965889 * (49201843662500000000 : Int) = (673283821200389256111 : Int) * 313977208394829445000 * (9840368732500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G009082P00U / q11EdgeS002G009082Y) = N3.frac (673283821200389256111) (49201843662500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G009082P00AtanArgument = N3.frac (673283821200389256111) (49201843662500000000) := rfl
  have hInt10 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (673283821200389256111 : Int) * 49201843662500000000 = (673283821200389256111 : Int) * 49201843662500000000 := rfl
  have hBridge13 : (q11EdgeS002G009082P00U / q11EdgeS002G009082Y) = q11EdgeS002G009082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G009082P00LogK : Int := 2
def q11EdgeS002G009082P00LogDown : Rat := ((1270729291327 : Rat) / 1099511627776)
def q11EdgeS002G009082P00LogUp : Rat := ((19855145177 : Rat) / 17179869184)
def q11EdgeS002G009082P00LogY : Rat := ((171217663551 : Rat) / 2370240919103)
theorem q11EdgeS002G009082P00LogK_exact : logRed q11EdgeS002G009082P00LogArgument = q11EdgeS002G009082P00LogK := by
  have hBridge1 : q11EdgeS002G009082P00LogArgument = N3.frac (455731925309986820537585464226719950844321) (98581687391410157710469410639008025000000) := rfl
  have hInt2 : (98581687391410157710469410639008025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5261713923114923413108312974583414589919 : Int) * 455731925309986820537585464226719950844321 + (24324304848736743730573180244220471345841 : Int) * 98581687391410157710469410639008025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G009082P00LogArgument.num = (455731925309986820537585464226719950844321 : Int) ∧ q11EdgeS002G009082P00LogArgument.den = (98581687391410157710469410639008025000000 : Nat) := N3.canonical hInt2 (-5261713923114923413108312974583414589919) (24324304848736743730573180244220471345841) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 455731925309986820537585464226719950844321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (455731925309986820537585464226719950844321 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 455731925309986820537585464226719950844321 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98581687391410157710469410639008025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98581687391410157710469410639008025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98581687391410157710469410639008025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (394326749565640630841877642556032100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (455731925309986820537585464226719950844321 : Int) * 1 * (394326749565640630841877642556032100000000 : Int) = (455731925309986820537585464226719950844321 : Int) * 98581687391410157710469410639008025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G009082P00LogArgument / pow2z (2 : Int)) = N3.frac (455731925309986820537585464226719950844321) (394326749565640630841877642556032100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (394326749565640630841877642556032100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394326749565640630841877642556032099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (455731925309986820537585464226719950844321 : Int) * 3 ≤ (4 : Int) * 394326749565640630841877642556032100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210111222332602061754754177543968547467037 rfl
  have hBridge42 : (q11EdgeS002G009082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (394326749565640630841877642556032100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394326749565640630841877642556032099999999 rfl
  have hInt45 : (2 : Int) * 394326749565640630841877642556032100000000 ≤ (455731925309986820537585464226719950844321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 578542276798679199929001107568095652532963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G009082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G009082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G009082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 455731925309986820537585464226719950844321 : Int) - (Nat.log2 98581687391410157710469410639008025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G009082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G009082P00LogDown_exact : rdn (q11EdgeS002G009082P00LogArgument / pow2z q11EdgeS002G009082P00LogK) = q11EdgeS002G009082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G009082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G009082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P00LogArgument = N3.frac (455731925309986820537585464226719950844321) (98581687391410157710469410639008025000000) := rfl
  have hInt10 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (394326749565640630841877642556032100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (455731925309986820537585464226719950844321 : Int) * 1 * (394326749565640630841877642556032100000000 : Int) = (455731925309986820537585464226719950844321 : Int) * 98581687391410157710469410639008025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P00LogArgument / pow2z q11EdgeS002G009082P00LogK) = N3.frac (455731925309986820537585464226719950844321) (394326749565640630841877642556032100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (394326749565640630841877642556032100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1270729291327 : Int) * 394326749565640630841877642556032100000000 ≤ (455731925309986820537585464226719950844321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 248138539930985041365382944070491575460096 rfl
  have hInt18 : (455731925309986820537585464226719950844321 : Int) * 1099511627776 < ((1270729291327 : Int)+1) * 394326749565640630841877642556032100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146188209634655589476494698485540524539903 rfl
  have hBridge19 : (rdn (q11EdgeS002G009082P00LogArgument / pow2z q11EdgeS002G009082P00LogK)) = N3.frac (1270729291327) 1099511627776 := root129_rdn_cert (1270729291327 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082P00LogDown = N3.frac (1270729291327) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1270729291327 : Int) * 1099511627776 = (1270729291327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G009082P00LogArgument / pow2z q11EdgeS002G009082P00LogK)) = q11EdgeS002G009082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082P00LogUp_exact : rup (q11EdgeS002G009082P00LogArgument / pow2z q11EdgeS002G009082P00LogK) = q11EdgeS002G009082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G009082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G009082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P00LogArgument = N3.frac (455731925309986820537585464226719950844321) (98581687391410157710469410639008025000000) := rfl
  have hInt10 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (394326749565640630841877642556032100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (455731925309986820537585464226719950844321 : Int) * 1 * (394326749565640630841877642556032100000000 : Int) = (455731925309986820537585464226719950844321 : Int) * 98581687391410157710469410639008025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P00LogArgument / pow2z q11EdgeS002G009082P00LogK) = N3.frac (455731925309986820537585464226719950844321) (394326749565640630841877642556032100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (394326749565640630841877642556032100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1270729291328 : Int)-1) * 394326749565640630841877642556032100000000 < (455731925309986820537585464226719950844321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 248138539930985041365382944070491575460095 rfl
  have hInt18 : (455731925309986820537585464226719950844321 : Int) * 1099511627776 ≤ (1270729291328 : Int) * 394326749565640630841877642556032100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146188209634655589476494698485540524539904 rfl
  have hBridge19 : (rup (q11EdgeS002G009082P00LogArgument / pow2z q11EdgeS002G009082P00LogK)) = N3.frac (1270729291328) 1099511627776 := root129_rup_cert (1270729291328 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082P00LogUp = N3.frac (19855145177) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1270729291328 : Int) * 17179869184 = (19855145177 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G009082P00LogArgument / pow2z q11EdgeS002G009082P00LogK)) = q11EdgeS002G009082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082P00LogY_exact : logCoordinate q11EdgeS002G009082P00LogDown = q11EdgeS002G009082P00LogY := by
  have hBridge1 : q11EdgeS002G009082P00LogDown = N3.frac (1270729291327) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1270729291327 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (171217663551 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G009082P00LogDown - (1 : Rat)) = N3.frac (171217663551) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1270729291327 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2370240919103 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G009082P00LogDown + (1 : Rat)) = N3.frac (2370240919103) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (171217663551 : Int) * 1099511627776 * (2370240919103 : Int) = (171217663551 : Int) * 1099511627776 * (2370240919103 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G009082P00LogDown - (1 : Rat)) / (q11EdgeS002G009082P00LogDown + (1 : Rat))) = N3.frac (171217663551) (2370240919103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G009082P00LogDown = ((q11EdgeS002G009082P00LogDown - (1 : Rat)) / (q11EdgeS002G009082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G009082P00LogDown = N3.frac (171217663551) (2370240919103) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G009082P00LogY = N3.frac (171217663551) (2370240919103) := rfl
  have hInt23 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (171217663551 : Int) * 2370240919103 = (171217663551 : Int) * 2370240919103 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G009082P00LogDown = q11EdgeS002G009082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G009082P00LogH0 : Rat := ((196223071100404458818619277518824111581607269340176621791235378241195835204729506053333762411667677688148378971906493291009188 : Rat) / 195881291201991794061308241662240482512656390359582121482004946026403170471013880441825751208783123131056843551626552123671715)
def q11EdgeS002G009082P00LogH1 : Rat := ((34976040116754880418925582075414313995967730735842929110581620316402398569837683730599238011697350019 : Rat) / 104599408847396568222682727062012679332257877303668829689745283037922136449881380907247728243781516905)
def q11EdgeS002G009082P00LogH2 : Rat := ((1245877262221635891401596471868592778296465103980472758580939278660135639328 : Rat) / 6206160353598197217557663971743839828850861367282212295382251896801546948515)
def q11EdgeS002G009082P00LogH3 : Rat := ((31691039580034047182991366473383129496334597969925 : Rat) / 220936772543907680085239594037712391323281537020167)
def q11EdgeS002G009082P00LogH4 : Rat := ((5642027414118122454448828 : Rat) / 50562378131312107712921481)
def q11EdgeS002G009082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082P00LogP1 : Rat := ((29315488311863433929601 : Rat) / 5618042014590234190324609)
def q11EdgeS002G009082P00LogP2 : Rat := ((859397854963001607262823342938608224624019201 : Rat) / 31562396077701097155034227719673198760468791002881)
def q11EdgeS002G009082P00LogP3 : Rat := ((25193667772408380222188885152999732260165250991039994500489906268801 : Rat) / 177318867245662777644504684906966852252881753350920351296635768480044198529)
def q11EdgeS002G009082P00LogP4 : Rat := ((738564673115008346287814485395872976260323871294509496453440253089832768374418011216678401 : Rat) / 996184846165681602120787876781073136497694069558750758949955076551639394760775056259502173750300161)
def q11EdgeS002G009082P00LogP5 : Rat := ((21651384042258264932240035482204394685267753172008756407496086992490479844885647968507862733067878637846091248001 : Rat) / 5596608320056908401751664047492585214647325438845203470914427029325804870600396584052164320250946375173052672903615774962049)
def q11EdgeS002G009082P00LogP6 : Rat := ((634720895826488635269131404757352330740572753428228166597753544030299340716483302942504850030779795993422392376357131341210517665977601 : Rat) / 31441980681284979852343199327804076078971995988129201601980524918908049907857145341726441603509088019046023375323555102367110597631203085349965763841)
theorem q11EdgeS002G009082P00LogH6_exact : hsum (q11EdgeS002G009082P00LogY ^ 2) 6 0 = q11EdgeS002G009082P00LogH6 := by
  have hBridge1 : q11EdgeS002G009082P00LogY = N3.frac (171217663551) (2370240919103) := rfl
  have hInt2 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171217663551 : Int) * (171217663551 : Int) * (5618042014590234190324609 : Int) = (29315488311863433929601 : Int) * 2370240919103 * 2370240919103 := rfl
  have hBridge6 : (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) = N3.frac (29315488311863433929601) (5618042014590234190324609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P00LogY ^ 2) = (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) := pow_two q11EdgeS002G009082P00LogY
  have hBridge8 : (q11EdgeS002G009082P00LogY ^ 2) = N3.frac (29315488311863433929601) (5618042014590234190324609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G009082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G009082P00LogH5_exact : hsum (q11EdgeS002G009082P00LogY ^ 2) 5 1 = q11EdgeS002G009082P00LogH5 := by
  have hBridge1 : q11EdgeS002G009082P00LogY = N3.frac (171217663551) (2370240919103) := rfl
  have hInt2 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171217663551 : Int) * (171217663551 : Int) * (5618042014590234190324609 : Int) = (29315488311863433929601 : Int) * 2370240919103 * 2370240919103 := rfl
  have hBridge6 : (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) = N3.frac (29315488311863433929601) (5618042014590234190324609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P00LogY ^ 2) = (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) := pow_two q11EdgeS002G009082P00LogY
  have hBridge8 : (q11EdgeS002G009082P00LogY ^ 2) = N3.frac (29315488311863433929601) (5618042014590234190324609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29315488311863433929601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5618042014590234190324609 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G009082P00LogY ^ 2) * q11EdgeS002G009082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082P00LogY ^ 2) * q11EdgeS002G009082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082P00LogY ^ 2) * q11EdgeS002G009082P00LogH6)) = q11EdgeS002G009082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P00LogY ^ 2) 5 0 q11EdgeS002G009082P00LogH6 q11EdgeS002G009082P00LogH5 q11EdgeS002G009082P00LogH6_exact hBridge32
theorem q11EdgeS002G009082P00LogH4_exact : hsum (q11EdgeS002G009082P00LogY ^ 2) 4 2 = q11EdgeS002G009082P00LogH4 := by
  have hBridge1 : q11EdgeS002G009082P00LogY = N3.frac (171217663551) (2370240919103) := rfl
  have hInt2 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171217663551 : Int) * (171217663551 : Int) * (5618042014590234190324609 : Int) = (29315488311863433929601 : Int) * 2370240919103 * 2370240919103 := rfl
  have hBridge6 : (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) = N3.frac (29315488311863433929601) (5618042014590234190324609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P00LogY ^ 2) = (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) := pow_two q11EdgeS002G009082P00LogY
  have hBridge8 : (q11EdgeS002G009082P00LogY ^ 2) = N3.frac (29315488311863433929601) (5618042014590234190324609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P00LogH4 = N3.frac (5642027414118122454448828) (50562378131312107712921481) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29315488311863433929601 : Int) * (1 : Int) * (5618042014590234190324609 : Int) = (2665044391987584902691 : Int) * 5618042014590234190324609 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G009082P00LogY ^ 2) * q11EdgeS002G009082P00LogH5) = N3.frac (2665044391987584902691) (5618042014590234190324609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50562378131312107712921481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5618042014590234190324609 + (2665044391987584902691 : Int) * 9) * (50562378131312107712921481 : Int) = (5642027414118122454448828 : Int) * 9 * 5618042014590234190324609 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082P00LogY ^ 2) * q11EdgeS002G009082P00LogH5)) = N3.frac (5642027414118122454448828) (50562378131312107712921481) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50562378131312107712921481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50562378131312107712921481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5642027414118122454448828 : Int) * 50562378131312107712921481 = (5642027414118122454448828 : Int) * 50562378131312107712921481 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082P00LogY ^ 2) * q11EdgeS002G009082P00LogH5)) = q11EdgeS002G009082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P00LogY ^ 2) 4 1 q11EdgeS002G009082P00LogH5 q11EdgeS002G009082P00LogH4 q11EdgeS002G009082P00LogH5_exact hBridge32
theorem q11EdgeS002G009082P00LogH3_exact : hsum (q11EdgeS002G009082P00LogY ^ 2) 3 3 = q11EdgeS002G009082P00LogH3 := by
  have hBridge1 : q11EdgeS002G009082P00LogY = N3.frac (171217663551) (2370240919103) := rfl
  have hInt2 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171217663551 : Int) * (171217663551 : Int) * (5618042014590234190324609 : Int) = (29315488311863433929601 : Int) * 2370240919103 * 2370240919103 := rfl
  have hBridge6 : (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) = N3.frac (29315488311863433929601) (5618042014590234190324609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P00LogY ^ 2) = (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) := pow_two q11EdgeS002G009082P00LogY
  have hBridge8 : (q11EdgeS002G009082P00LogY ^ 2) = N3.frac (29315488311863433929601) (5618042014590234190324609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P00LogH3 = N3.frac (31691039580034047182991366473383129496334597969925) (220936772543907680085239594037712391323281537020167) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P00LogH4 = N3.frac (5642027414118122454448828) (50562378131312107712921481) := rfl
  have hInt19 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50562378131312107712921481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31562396077701097155034227719673198760468791002881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29315488311863433929601 : Int) * (5642027414118122454448828 : Int) * (31562396077701097155034227719673198760468791002881 : Int) = (18377643190421432565305536244275819409400995292 : Int) * 5618042014590234190324609 * 50562378131312107712921481 := rfl
  have hBridge23 : ((q11EdgeS002G009082P00LogY ^ 2) * q11EdgeS002G009082P00LogH4) = N3.frac (18377643190421432565305536244275819409400995292) (31562396077701097155034227719673198760468791002881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31562396077701097155034227719673198760468791002881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (220936772543907680085239594037712391323281537020167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31562396077701097155034227719673198760468791002881 + (18377643190421432565305536244275819409400995292 : Int) * 7) * (220936772543907680085239594037712391323281537020167 : Int) = (31691039580034047182991366473383129496334597969925 : Int) * 7 * 31562396077701097155034227719673198760468791002881 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082P00LogY ^ 2) * q11EdgeS002G009082P00LogH4)) = N3.frac (31691039580034047182991366473383129496334597969925) (220936772543907680085239594037712391323281537020167) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (220936772543907680085239594037712391323281537020167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (220936772543907680085239594037712391323281537020167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31691039580034047182991366473383129496334597969925 : Int) * 220936772543907680085239594037712391323281537020167 = (31691039580034047182991366473383129496334597969925 : Int) * 220936772543907680085239594037712391323281537020167 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082P00LogY ^ 2) * q11EdgeS002G009082P00LogH4)) = q11EdgeS002G009082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P00LogY ^ 2) 3 2 q11EdgeS002G009082P00LogH4 q11EdgeS002G009082P00LogH3 q11EdgeS002G009082P00LogH4_exact hBridge32
theorem q11EdgeS002G009082P00LogH2_exact : hsum (q11EdgeS002G009082P00LogY ^ 2) 2 4 = q11EdgeS002G009082P00LogH2 := by
  have hBridge1 : q11EdgeS002G009082P00LogY = N3.frac (171217663551) (2370240919103) := rfl
  have hInt2 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171217663551 : Int) * (171217663551 : Int) * (5618042014590234190324609 : Int) = (29315488311863433929601 : Int) * 2370240919103 * 2370240919103 := rfl
  have hBridge6 : (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) = N3.frac (29315488311863433929601) (5618042014590234190324609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P00LogY ^ 2) = (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) := pow_two q11EdgeS002G009082P00LogY
  have hBridge8 : (q11EdgeS002G009082P00LogY ^ 2) = N3.frac (29315488311863433929601) (5618042014590234190324609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P00LogH2 = N3.frac (1245877262221635891401596471868592778296465103980472758580939278660135639328) (6206160353598197217557663971743839828850861367282212295382251896801546948515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P00LogH3 = N3.frac (31691039580034047182991366473383129496334597969925) (220936772543907680085239594037712391323281537020167) := rfl
  have hInt19 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (220936772543907680085239594037712391323281537020167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1241232070719639443511532794348767965770172273456442459076450379360309389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29315488311863433929601 : Int) * (31691039580034047182991366473383129496334597969925 : Int) * (1241232070719639443511532794348767965770172273456442459076450379360309389703 : Int) = (929038300399289578012735503964962505258566104806059900897779859965249925 : Int) * 5618042014590234190324609 * 220936772543907680085239594037712391323281537020167 := rfl
  have hBridge23 : ((q11EdgeS002G009082P00LogY ^ 2) * q11EdgeS002G009082P00LogH3) = N3.frac (929038300399289578012735503964962505258566104806059900897779859965249925) (1241232070719639443511532794348767965770172273456442459076450379360309389703) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1241232070719639443511532794348767965770172273456442459076450379360309389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6206160353598197217557663971743839828850861367282212295382251896801546948515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1241232070719639443511532794348767965770172273456442459076450379360309389703 + (929038300399289578012735503964962505258566104806059900897779859965249925 : Int) * 5) * (6206160353598197217557663971743839828850861367282212295382251896801546948515 : Int) = (1245877262221635891401596471868592778296465103980472758580939278660135639328 : Int) * 5 * 1241232070719639443511532794348767965770172273456442459076450379360309389703 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082P00LogY ^ 2) * q11EdgeS002G009082P00LogH3)) = N3.frac (1245877262221635891401596471868592778296465103980472758580939278660135639328) (6206160353598197217557663971743839828850861367282212295382251896801546948515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6206160353598197217557663971743839828850861367282212295382251896801546948515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6206160353598197217557663971743839828850861367282212295382251896801546948515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1245877262221635891401596471868592778296465103980472758580939278660135639328 : Int) * 6206160353598197217557663971743839828850861367282212295382251896801546948515 = (1245877262221635891401596471868592778296465103980472758580939278660135639328 : Int) * 6206160353598197217557663971743839828850861367282212295382251896801546948515 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082P00LogY ^ 2) * q11EdgeS002G009082P00LogH3)) = q11EdgeS002G009082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P00LogY ^ 2) 2 3 q11EdgeS002G009082P00LogH3 q11EdgeS002G009082P00LogH2 q11EdgeS002G009082P00LogH3_exact hBridge32
theorem q11EdgeS002G009082P00LogH1_exact : hsum (q11EdgeS002G009082P00LogY ^ 2) 1 5 = q11EdgeS002G009082P00LogH1 := by
  have hBridge1 : q11EdgeS002G009082P00LogY = N3.frac (171217663551) (2370240919103) := rfl
  have hInt2 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171217663551 : Int) * (171217663551 : Int) * (5618042014590234190324609 : Int) = (29315488311863433929601 : Int) * 2370240919103 * 2370240919103 := rfl
  have hBridge6 : (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) = N3.frac (29315488311863433929601) (5618042014590234190324609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P00LogY ^ 2) = (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) := pow_two q11EdgeS002G009082P00LogY
  have hBridge8 : (q11EdgeS002G009082P00LogY ^ 2) = N3.frac (29315488311863433929601) (5618042014590234190324609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P00LogH1 = N3.frac (34976040116754880418925582075414313995967730735842929110581620316402398569837683730599238011697350019) (104599408847396568222682727062012679332257877303668829689745283037922136449881380907247728243781516905) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P00LogH2 = N3.frac (1245877262221635891401596471868592778296465103980472758580939278660135639328) (6206160353598197217557663971743839828850861367282212295382251896801546948515) := rfl
  have hInt19 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6206160353598197217557663971743839828850861367282212295382251896801546948515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34866469615798856074227575687337559777419292434556276563248427679307378816627126969082576081260505635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29315488311863433929601 : Int) * (1245877262221635891401596471868592778296465103980472758580939278660135639328 : Int) * (34866469615798856074227575687337559777419292434556276563248427679307378816627126969082576081260505635 : Int) = (36523500318674781566002129358918072849479433762217515777730879031673251070185587172220643478948128 : Int) * 5618042014590234190324609 * 6206160353598197217557663971743839828850861367282212295382251896801546948515 := rfl
  have hBridge23 : ((q11EdgeS002G009082P00LogY ^ 2) * q11EdgeS002G009082P00LogH2) = N3.frac (36523500318674781566002129358918072849479433762217515777730879031673251070185587172220643478948128) (34866469615798856074227575687337559777419292434556276563248427679307378816627126969082576081260505635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34866469615798856074227575687337559777419292434556276563248427679307378816627126969082576081260505635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (104599408847396568222682727062012679332257877303668829689745283037922136449881380907247728243781516905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34866469615798856074227575687337559777419292434556276563248427679307378816627126969082576081260505635 + (36523500318674781566002129358918072849479433762217515777730879031673251070185587172220643478948128 : Int) * 3) * (104599408847396568222682727062012679332257877303668829689745283037922136449881380907247728243781516905 : Int) = (34976040116754880418925582075414313995967730735842929110581620316402398569837683730599238011697350019 : Int) * 3 * 34866469615798856074227575687337559777419292434556276563248427679307378816627126969082576081260505635 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082P00LogY ^ 2) * q11EdgeS002G009082P00LogH2)) = N3.frac (34976040116754880418925582075414313995967730735842929110581620316402398569837683730599238011697350019) (104599408847396568222682727062012679332257877303668829689745283037922136449881380907247728243781516905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104599408847396568222682727062012679332257877303668829689745283037922136449881380907247728243781516905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (104599408847396568222682727062012679332257877303668829689745283037922136449881380907247728243781516905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34976040116754880418925582075414313995967730735842929110581620316402398569837683730599238011697350019 : Int) * 104599408847396568222682727062012679332257877303668829689745283037922136449881380907247728243781516905 = (34976040116754880418925582075414313995967730735842929110581620316402398569837683730599238011697350019 : Int) * 104599408847396568222682727062012679332257877303668829689745283037922136449881380907247728243781516905 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082P00LogY ^ 2) * q11EdgeS002G009082P00LogH2)) = q11EdgeS002G009082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P00LogY ^ 2) 1 4 q11EdgeS002G009082P00LogH2 q11EdgeS002G009082P00LogH1 q11EdgeS002G009082P00LogH2_exact hBridge32
theorem q11EdgeS002G009082P00LogH0_exact : hsum (q11EdgeS002G009082P00LogY ^ 2) 0 6 = q11EdgeS002G009082P00LogH0 := by
  have hBridge1 : q11EdgeS002G009082P00LogY = N3.frac (171217663551) (2370240919103) := rfl
  have hInt2 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171217663551 : Int) * (171217663551 : Int) * (5618042014590234190324609 : Int) = (29315488311863433929601 : Int) * 2370240919103 * 2370240919103 := rfl
  have hBridge6 : (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) = N3.frac (29315488311863433929601) (5618042014590234190324609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P00LogY ^ 2) = (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) := pow_two q11EdgeS002G009082P00LogY
  have hBridge8 : (q11EdgeS002G009082P00LogY ^ 2) = N3.frac (29315488311863433929601) (5618042014590234190324609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P00LogH0 = N3.frac (196223071100404458818619277518824111581607269340176621791235378241195835204729506053333762411667677688148378971906493291009188) (195881291201991794061308241662240482512656390359582121482004946026403170471013880441825751208783123131056843551626552123671715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P00LogH1 = N3.frac (34976040116754880418925582075414313995967730735842929110581620316402398569837683730599238011697350019) (104599408847396568222682727062012679332257877303668829689745283037922136449881380907247728243781516905) := rfl
  have hInt19 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (104599408847396568222682727062012679332257877303668829689745283037922136449881380907247728243781516905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (195881291201991794061308241662240482512656390359582121482004946026403170471013880441825751208783123131056843551626552123671715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29315488311863433929601 : Int) * (34976040116754880418925582075414313995967730735842929110581620316402398569837683730599238011697350019 : Int) * (195881291201991794061308241662240482512656390359582121482004946026403170471013880441825751208783123131056843551626552123671715 : Int) = (341779898412664757311035856583629068950878980594500309230432214792664733715625611508011202884554557091535420279941167337473 : Int) * 5618042014590234190324609 * 104599408847396568222682727062012679332257877303668829689745283037922136449881380907247728243781516905 := rfl
  have hBridge23 : ((q11EdgeS002G009082P00LogY ^ 2) * q11EdgeS002G009082P00LogH1) = N3.frac (341779898412664757311035856583629068950878980594500309230432214792664733715625611508011202884554557091535420279941167337473) (195881291201991794061308241662240482512656390359582121482004946026403170471013880441825751208783123131056843551626552123671715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (195881291201991794061308241662240482512656390359582121482004946026403170471013880441825751208783123131056843551626552123671715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (195881291201991794061308241662240482512656390359582121482004946026403170471013880441825751208783123131056843551626552123671715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 195881291201991794061308241662240482512656390359582121482004946026403170471013880441825751208783123131056843551626552123671715 + (341779898412664757311035856583629068950878980594500309230432214792664733715625611508011202884554557091535420279941167337473 : Int) * 1) * (195881291201991794061308241662240482512656390359582121482004946026403170471013880441825751208783123131056843551626552123671715 : Int) = (196223071100404458818619277518824111581607269340176621791235378241195835204729506053333762411667677688148378971906493291009188 : Int) * 1 * 195881291201991794061308241662240482512656390359582121482004946026403170471013880441825751208783123131056843551626552123671715 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082P00LogY ^ 2) * q11EdgeS002G009082P00LogH1)) = N3.frac (196223071100404458818619277518824111581607269340176621791235378241195835204729506053333762411667677688148378971906493291009188) (195881291201991794061308241662240482512656390359582121482004946026403170471013880441825751208783123131056843551626552123671715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (195881291201991794061308241662240482512656390359582121482004946026403170471013880441825751208783123131056843551626552123671715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (195881291201991794061308241662240482512656390359582121482004946026403170471013880441825751208783123131056843551626552123671715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (196223071100404458818619277518824111581607269340176621791235378241195835204729506053333762411667677688148378971906493291009188 : Int) * 195881291201991794061308241662240482512656390359582121482004946026403170471013880441825751208783123131056843551626552123671715 = (196223071100404458818619277518824111581607269340176621791235378241195835204729506053333762411667677688148378971906493291009188 : Int) * 195881291201991794061308241662240482512656390359582121482004946026403170471013880441825751208783123131056843551626552123671715 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082P00LogY ^ 2) * q11EdgeS002G009082P00LogH1)) = q11EdgeS002G009082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P00LogY ^ 2) 0 5 q11EdgeS002G009082P00LogH1 q11EdgeS002G009082P00LogH0 q11EdgeS002G009082P00LogH1_exact hBridge32
theorem q11EdgeS002G009082P00LogP0_exact : (q11EdgeS002G009082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G009082P00LogP0 := by
  have hBridge1 : q11EdgeS002G009082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G009082P00LogP1_exact : (q11EdgeS002G009082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G009082P00LogP1 := by
  have hBridge1 : q11EdgeS002G009082P00LogP1 = N3.frac (29315488311863433929601) (5618042014590234190324609) := rfl
  have hBridge2 : q11EdgeS002G009082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082P00LogY = N3.frac (171217663551) (2370240919103) := rfl
  have hInt4 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171217663551 : Int) * (171217663551 : Int) * (5618042014590234190324609 : Int) = (29315488311863433929601 : Int) * 2370240919103 * 2370240919103 := rfl
  have hBridge8 : (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) = N3.frac (29315488311863433929601) (5618042014590234190324609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P00LogY ^ 2) = (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) := pow_two q11EdgeS002G009082P00LogY
  have hBridge10 : (q11EdgeS002G009082P00LogY ^ 2) = N3.frac (29315488311863433929601) (5618042014590234190324609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29315488311863433929601 : Int) * (5618042014590234190324609 : Int) = (29315488311863433929601 : Int) * 1 * 5618042014590234190324609 := rfl
  have hBridge15 : (q11EdgeS002G009082P00LogP0 * (q11EdgeS002G009082P00LogY ^ 2)) = N3.frac (29315488311863433929601) (5618042014590234190324609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29315488311863433929601 : Int) * 5618042014590234190324609 = (29315488311863433929601 : Int) * 5618042014590234190324609 := rfl
  have hBridge19 : (q11EdgeS002G009082P00LogP0 * (q11EdgeS002G009082P00LogY ^ 2)) = q11EdgeS002G009082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P00LogY ^ 2) 0 q11EdgeS002G009082P00LogP0 q11EdgeS002G009082P00LogP1 q11EdgeS002G009082P00LogP0_exact hBridge19
theorem q11EdgeS002G009082P00LogP2_exact : (q11EdgeS002G009082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G009082P00LogP2 := by
  have hBridge1 : q11EdgeS002G009082P00LogP2 = N3.frac (859397854963001607262823342938608224624019201) (31562396077701097155034227719673198760468791002881) := rfl
  have hBridge2 : q11EdgeS002G009082P00LogP1 = N3.frac (29315488311863433929601) (5618042014590234190324609) := rfl
  have hBridge3 : q11EdgeS002G009082P00LogY = N3.frac (171217663551) (2370240919103) := rfl
  have hInt4 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171217663551 : Int) * (171217663551 : Int) * (5618042014590234190324609 : Int) = (29315488311863433929601 : Int) * 2370240919103 * 2370240919103 := rfl
  have hBridge8 : (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) = N3.frac (29315488311863433929601) (5618042014590234190324609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P00LogY ^ 2) = (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) := pow_two q11EdgeS002G009082P00LogY
  have hBridge10 : (q11EdgeS002G009082P00LogY ^ 2) = N3.frac (29315488311863433929601) (5618042014590234190324609) := hBridge9.trans hBridge8
  have hInt11 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31562396077701097155034227719673198760468791002881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29315488311863433929601 : Int) * (29315488311863433929601 : Int) * (31562396077701097155034227719673198760468791002881 : Int) = (859397854963001607262823342938608224624019201 : Int) * 5618042014590234190324609 * 5618042014590234190324609 := rfl
  have hBridge15 : (q11EdgeS002G009082P00LogP1 * (q11EdgeS002G009082P00LogY ^ 2)) = N3.frac (859397854963001607262823342938608224624019201) (31562396077701097155034227719673198760468791002881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31562396077701097155034227719673198760468791002881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31562396077701097155034227719673198760468791002881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (859397854963001607262823342938608224624019201 : Int) * 31562396077701097155034227719673198760468791002881 = (859397854963001607262823342938608224624019201 : Int) * 31562396077701097155034227719673198760468791002881 := rfl
  have hBridge19 : (q11EdgeS002G009082P00LogP1 * (q11EdgeS002G009082P00LogY ^ 2)) = q11EdgeS002G009082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P00LogY ^ 2) 1 q11EdgeS002G009082P00LogP1 q11EdgeS002G009082P00LogP2 q11EdgeS002G009082P00LogP1_exact hBridge19
theorem q11EdgeS002G009082P00LogP3_exact : (q11EdgeS002G009082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G009082P00LogP3 := by
  have hBridge1 : q11EdgeS002G009082P00LogP3 = N3.frac (25193667772408380222188885152999732260165250991039994500489906268801) (177318867245662777644504684906966852252881753350920351296635768480044198529) := rfl
  have hBridge2 : q11EdgeS002G009082P00LogP2 = N3.frac (859397854963001607262823342938608224624019201) (31562396077701097155034227719673198760468791002881) := rfl
  have hBridge3 : q11EdgeS002G009082P00LogY = N3.frac (171217663551) (2370240919103) := rfl
  have hInt4 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171217663551 : Int) * (171217663551 : Int) * (5618042014590234190324609 : Int) = (29315488311863433929601 : Int) * 2370240919103 * 2370240919103 := rfl
  have hBridge8 : (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) = N3.frac (29315488311863433929601) (5618042014590234190324609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P00LogY ^ 2) = (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) := pow_two q11EdgeS002G009082P00LogY
  have hBridge10 : (q11EdgeS002G009082P00LogY ^ 2) = N3.frac (29315488311863433929601) (5618042014590234190324609) := hBridge9.trans hBridge8
  have hInt11 : (31562396077701097155034227719673198760468791002881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (177318867245662777644504684906966852252881753350920351296635768480044198529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (859397854963001607262823342938608224624019201 : Int) * (29315488311863433929601 : Int) * (177318867245662777644504684906966852252881753350920351296635768480044198529 : Int) = (25193667772408380222188885152999732260165250991039994500489906268801 : Int) * 31562396077701097155034227719673198760468791002881 * 5618042014590234190324609 := rfl
  have hBridge15 : (q11EdgeS002G009082P00LogP2 * (q11EdgeS002G009082P00LogY ^ 2)) = N3.frac (25193667772408380222188885152999732260165250991039994500489906268801) (177318867245662777644504684906966852252881753350920351296635768480044198529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (177318867245662777644504684906966852252881753350920351296635768480044198529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (177318867245662777644504684906966852252881753350920351296635768480044198529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25193667772408380222188885152999732260165250991039994500489906268801 : Int) * 177318867245662777644504684906966852252881753350920351296635768480044198529 = (25193667772408380222188885152999732260165250991039994500489906268801 : Int) * 177318867245662777644504684906966852252881753350920351296635768480044198529 := rfl
  have hBridge19 : (q11EdgeS002G009082P00LogP2 * (q11EdgeS002G009082P00LogY ^ 2)) = q11EdgeS002G009082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P00LogY ^ 2) 2 q11EdgeS002G009082P00LogP2 q11EdgeS002G009082P00LogP3 q11EdgeS002G009082P00LogP2_exact hBridge19
theorem q11EdgeS002G009082P00LogP4_exact : (q11EdgeS002G009082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G009082P00LogP4 := by
  have hBridge1 : q11EdgeS002G009082P00LogP4 = N3.frac (738564673115008346287814485395872976260323871294509496453440253089832768374418011216678401) (996184846165681602120787876781073136497694069558750758949955076551639394760775056259502173750300161) := rfl
  have hBridge2 : q11EdgeS002G009082P00LogP3 = N3.frac (25193667772408380222188885152999732260165250991039994500489906268801) (177318867245662777644504684906966852252881753350920351296635768480044198529) := rfl
  have hBridge3 : q11EdgeS002G009082P00LogY = N3.frac (171217663551) (2370240919103) := rfl
  have hInt4 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171217663551 : Int) * (171217663551 : Int) * (5618042014590234190324609 : Int) = (29315488311863433929601 : Int) * 2370240919103 * 2370240919103 := rfl
  have hBridge8 : (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) = N3.frac (29315488311863433929601) (5618042014590234190324609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P00LogY ^ 2) = (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) := pow_two q11EdgeS002G009082P00LogY
  have hBridge10 : (q11EdgeS002G009082P00LogY ^ 2) = N3.frac (29315488311863433929601) (5618042014590234190324609) := hBridge9.trans hBridge8
  have hInt11 : (177318867245662777644504684906966852252881753350920351296635768480044198529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (996184846165681602120787876781073136497694069558750758949955076551639394760775056259502173750300161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25193667772408380222188885152999732260165250991039994500489906268801 : Int) * (29315488311863433929601 : Int) * (996184846165681602120787876781073136497694069558750758949955076551639394760775056259502173750300161 : Int) = (738564673115008346287814485395872976260323871294509496453440253089832768374418011216678401 : Int) * 177318867245662777644504684906966852252881753350920351296635768480044198529 * 5618042014590234190324609 := rfl
  have hBridge15 : (q11EdgeS002G009082P00LogP3 * (q11EdgeS002G009082P00LogY ^ 2)) = N3.frac (738564673115008346287814485395872976260323871294509496453440253089832768374418011216678401) (996184846165681602120787876781073136497694069558750758949955076551639394760775056259502173750300161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (996184846165681602120787876781073136497694069558750758949955076551639394760775056259502173750300161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (996184846165681602120787876781073136497694069558750758949955076551639394760775056259502173750300161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (738564673115008346287814485395872976260323871294509496453440253089832768374418011216678401 : Int) * 996184846165681602120787876781073136497694069558750758949955076551639394760775056259502173750300161 = (738564673115008346287814485395872976260323871294509496453440253089832768374418011216678401 : Int) * 996184846165681602120787876781073136497694069558750758949955076551639394760775056259502173750300161 := rfl
  have hBridge19 : (q11EdgeS002G009082P00LogP3 * (q11EdgeS002G009082P00LogY ^ 2)) = q11EdgeS002G009082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P00LogY ^ 2) 3 q11EdgeS002G009082P00LogP3 q11EdgeS002G009082P00LogP4 q11EdgeS002G009082P00LogP3_exact hBridge19
theorem q11EdgeS002G009082P00LogP5_exact : (q11EdgeS002G009082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G009082P00LogP5 := by
  have hBridge1 : q11EdgeS002G009082P00LogP5 = N3.frac (21651384042258264932240035482204394685267753172008756407496086992490479844885647968507862733067878637846091248001) (5596608320056908401751664047492585214647325438845203470914427029325804870600396584052164320250946375173052672903615774962049) := rfl
  have hBridge2 : q11EdgeS002G009082P00LogP4 = N3.frac (738564673115008346287814485395872976260323871294509496453440253089832768374418011216678401) (996184846165681602120787876781073136497694069558750758949955076551639394760775056259502173750300161) := rfl
  have hBridge3 : q11EdgeS002G009082P00LogY = N3.frac (171217663551) (2370240919103) := rfl
  have hInt4 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171217663551 : Int) * (171217663551 : Int) * (5618042014590234190324609 : Int) = (29315488311863433929601 : Int) * 2370240919103 * 2370240919103 := rfl
  have hBridge8 : (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) = N3.frac (29315488311863433929601) (5618042014590234190324609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P00LogY ^ 2) = (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) := pow_two q11EdgeS002G009082P00LogY
  have hBridge10 : (q11EdgeS002G009082P00LogY ^ 2) = N3.frac (29315488311863433929601) (5618042014590234190324609) := hBridge9.trans hBridge8
  have hInt11 : (996184846165681602120787876781073136497694069558750758949955076551639394760775056259502173750300161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5596608320056908401751664047492585214647325438845203470914427029325804870600396584052164320250946375173052672903615774962049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (738564673115008346287814485395872976260323871294509496453440253089832768374418011216678401 : Int) * (29315488311863433929601 : Int) * (5596608320056908401751664047492585214647325438845203470914427029325804870600396584052164320250946375173052672903615774962049 : Int) = (21651384042258264932240035482204394685267753172008756407496086992490479844885647968507862733067878637846091248001 : Int) * 996184846165681602120787876781073136497694069558750758949955076551639394760775056259502173750300161 * 5618042014590234190324609 := rfl
  have hBridge15 : (q11EdgeS002G009082P00LogP4 * (q11EdgeS002G009082P00LogY ^ 2)) = N3.frac (21651384042258264932240035482204394685267753172008756407496086992490479844885647968507862733067878637846091248001) (5596608320056908401751664047492585214647325438845203470914427029325804870600396584052164320250946375173052672903615774962049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5596608320056908401751664047492585214647325438845203470914427029325804870600396584052164320250946375173052672903615774962049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5596608320056908401751664047492585214647325438845203470914427029325804870600396584052164320250946375173052672903615774962049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21651384042258264932240035482204394685267753172008756407496086992490479844885647968507862733067878637846091248001 : Int) * 5596608320056908401751664047492585214647325438845203470914427029325804870600396584052164320250946375173052672903615774962049 = (21651384042258264932240035482204394685267753172008756407496086992490479844885647968507862733067878637846091248001 : Int) * 5596608320056908401751664047492585214647325438845203470914427029325804870600396584052164320250946375173052672903615774962049 := rfl
  have hBridge19 : (q11EdgeS002G009082P00LogP4 * (q11EdgeS002G009082P00LogY ^ 2)) = q11EdgeS002G009082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P00LogY ^ 2) 4 q11EdgeS002G009082P00LogP4 q11EdgeS002G009082P00LogP5 q11EdgeS002G009082P00LogP4_exact hBridge19
theorem q11EdgeS002G009082P00LogP6_exact : (q11EdgeS002G009082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G009082P00LogP6 := by
  have hBridge1 : q11EdgeS002G009082P00LogP6 = N3.frac (634720895826488635269131404757352330740572753428228166597753544030299340716483302942504850030779795993422392376357131341210517665977601) (31441980681284979852343199327804076078971995988129201601980524918908049907857145341726441603509088019046023375323555102367110597631203085349965763841) := rfl
  have hBridge2 : q11EdgeS002G009082P00LogP5 = N3.frac (21651384042258264932240035482204394685267753172008756407496086992490479844885647968507862733067878637846091248001) (5596608320056908401751664047492585214647325438845203470914427029325804870600396584052164320250946375173052672903615774962049) := rfl
  have hBridge3 : q11EdgeS002G009082P00LogY = N3.frac (171217663551) (2370240919103) := rfl
  have hInt4 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171217663551 : Int) * (171217663551 : Int) * (5618042014590234190324609 : Int) = (29315488311863433929601 : Int) * 2370240919103 * 2370240919103 := rfl
  have hBridge8 : (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) = N3.frac (29315488311863433929601) (5618042014590234190324609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P00LogY ^ 2) = (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) := pow_two q11EdgeS002G009082P00LogY
  have hBridge10 : (q11EdgeS002G009082P00LogY ^ 2) = N3.frac (29315488311863433929601) (5618042014590234190324609) := hBridge9.trans hBridge8
  have hInt11 : (5596608320056908401751664047492585214647325438845203470914427029325804870600396584052164320250946375173052672903615774962049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31441980681284979852343199327804076078971995988129201601980524918908049907857145341726441603509088019046023375323555102367110597631203085349965763841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21651384042258264932240035482204394685267753172008756407496086992490479844885647968507862733067878637846091248001 : Int) * (29315488311863433929601 : Int) * (31441980681284979852343199327804076078971995988129201601980524918908049907857145341726441603509088019046023375323555102367110597631203085349965763841 : Int) = (634720895826488635269131404757352330740572753428228166597753544030299340716483302942504850030779795993422392376357131341210517665977601 : Int) * 5596608320056908401751664047492585214647325438845203470914427029325804870600396584052164320250946375173052672903615774962049 * 5618042014590234190324609 := rfl
  have hBridge15 : (q11EdgeS002G009082P00LogP5 * (q11EdgeS002G009082P00LogY ^ 2)) = N3.frac (634720895826488635269131404757352330740572753428228166597753544030299340716483302942504850030779795993422392376357131341210517665977601) (31441980681284979852343199327804076078971995988129201601980524918908049907857145341726441603509088019046023375323555102367110597631203085349965763841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31441980681284979852343199327804076078971995988129201601980524918908049907857145341726441603509088019046023375323555102367110597631203085349965763841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31441980681284979852343199327804076078971995988129201601980524918908049907857145341726441603509088019046023375323555102367110597631203085349965763841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (634720895826488635269131404757352330740572753428228166597753544030299340716483302942504850030779795993422392376357131341210517665977601 : Int) * 31441980681284979852343199327804076078971995988129201601980524918908049907857145341726441603509088019046023375323555102367110597631203085349965763841 = (634720895826488635269131404757352330740572753428228166597753544030299340716483302942504850030779795993422392376357131341210517665977601 : Int) * 31441980681284979852343199327804076078971995988129201601980524918908049907857145341726441603509088019046023375323555102367110597631203085349965763841 := rfl
  have hBridge19 : (q11EdgeS002G009082P00LogP5 * (q11EdgeS002G009082P00LogY ^ 2)) = q11EdgeS002G009082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P00LogY ^ 2) 5 q11EdgeS002G009082P00LogP5 q11EdgeS002G009082P00LogP6 q11EdgeS002G009082P00LogP5_exact hBridge19
def q11EdgeS002G009082P00LogPositive : QI := ⟨((210421681465 : Rat) / 137438953472), ((841686725861 : Rat) / 549755813888)⟩
theorem q11EdgeS002G009082P00LogPositive_exact : logPos q11EdgeS002G009082P00LogArgument q11EdgeS002G009082P00LogK = q11EdgeS002G009082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G009082P00LogArgument q11EdgeS002G009082P00LogK q11EdgeS002G009082P00LogDown q11EdgeS002G009082P00LogUp q11EdgeS002G009082P00LogY q11EdgeS002G009082P00LogH0 q11EdgeS002G009082P00LogP6 q11EdgeS002G009082P00LogPositive
    q11EdgeS002G009082P00LogDown_exact q11EdgeS002G009082P00LogUp_exact q11EdgeS002G009082P00LogY_exact q11EdgeS002G009082P00LogH0_exact q11EdgeS002G009082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P00LogDown = N3.frac (1270729291327) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G009082P00LogUp = N3.frac (19855145177) (17179869184) := rfl
  have hBridge6 : q11EdgeS002G009082P00LogY = N3.frac (171217663551) (2370240919103) := rfl
  have hBridge7 : q11EdgeS002G009082P00LogH0 = N3.frac (196223071100404458818619277518824111581607269340176621791235378241195835204729506053333762411667677688148378971906493291009188) (195881291201991794061308241662240482512656390359582121482004946026403170471013880441825751208783123131056843551626552123671715) := rfl
  have hBridge8 : q11EdgeS002G009082P00LogP6 = N3.frac (634720895826488635269131404757352330740572753428228166597753544030299340716483302942504850030779795993422392376357131341210517665977601) (31441980681284979852343199327804076078971995988129201601980524918908049907857145341726441603509088019046023375323555102367110597631203085349965763841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1270729291327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1270729291326 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G009082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2370240919103 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2370240919102 rfl
  have hInt15 : (0 : Int) * 2370240919103 ≤ (171217663551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171217663551 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G009082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (195881291201991794061308241662240482512656390359582121482004946026403170471013880441825751208783123131056843551626552123671715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (464285851693691417580139143848097717761012881515922276284514003744813758482449129398703624268479523016350991983545397736230582284644271645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (171217663551 : Int) * (196223071100404458818619277518824111581607269340176621791235378241195835204729506053333762411667677688148378971906493291009188 : Int) * (464285851693691417580139143848097717761012881515922276284514003744813758482449129398703624268479523016350991983545397736230582284644271645 : Int) = (33596855768613001970026590392580724805926115921702198596767513952349294639985817771402117994509886795230898650977929249332249884233706588 : Int) * 2370240919103 * 195881291201991794061308241662240482512656390359582121482004946026403170471013880441825751208783123131056843551626552123671715 := rfl
  have hBridge21 : (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogH0) = N3.frac (33596855768613001970026590392580724805926115921702198596767513952349294639985817771402117994509886795230898650977929249332249884233706588) (464285851693691417580139143848097717761012881515922276284514003744813758482449129398703624268479523016350991983545397736230582284644271645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (464285851693691417580139143848097717761012881515922276284514003744813758482449129398703624268479523016350991983545397736230582284644271645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (464285851693691417580139143848097717761012881515922276284514003744813758482449129398703624268479523016350991983545397736230582284644271645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (33596855768613001970026590392580724805926115921702198596767513952349294639985817771402117994509886795230898650977929249332249884233706588 : Int) * (464285851693691417580139143848097717761012881515922276284514003744813758482449129398703624268479523016350991983545397736230582284644271645 : Int) = (67193711537226003940053180785161449611852231843404397193535027904698589279971635542804235989019773590461797301955858498664499768467413176 : Int) * 1 * 464285851693691417580139143848097717761012881515922276284514003744813758482449129398703624268479523016350991983545397736230582284644271645 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogH0)) = N3.frac (67193711537226003940053180785161449611852231843404397193535027904698589279971635542804235989019773590461797301955858498664499768467413176) (464285851693691417580139143848097717761012881515922276284514003744813758482449129398703624268479523016350991983545397736230582284644271645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31441980681284979852343199327804076078971995988129201601980524918908049907857145341726441603509088019046023375323555102367110597631203085349965763841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (74525069188427680756286782002925865068132320182301787482591899368899010756744714635999535963099037896276972014384125575840085473847834415651552206496075283554623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (171217663551 : Int) * (634720895826488635269131404757352330740572753428228166597753544030299340716483302942504850030779795993422392376357131341210517665977601 : Int) * (74525069188427680756286782002925865068132320182301787482591899368899010756744714635999535963099037896276972014384125575840085473847834415651552206496075283554623 : Int) = (108675428790409051227235293195752352158305060361512052054595742654197657068611953443119003709755767104570212986924622680998899794795894687520121151 : Int) * 2370240919103 * 31441980681284979852343199327804076078971995988129201601980524918908049907857145341726441603509088019046023375323555102367110597631203085349965763841 := rfl
  have hBridge31 : (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogP6) = N3.frac (108675428790409051227235293195752352158305060361512052054595742654197657068611953443119003709755767104570212986924622680998899794795894687520121151) (74525069188427680756286782002925865068132320182301787482591899368899010756744714635999535963099037896276972014384125575840085473847834415651552206496075283554623) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2370240919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (171217663551 : Int) * (171217663551 : Int) * (5618042014590234190324609 : Int) = (29315488311863433929601 : Int) * 2370240919103 * 2370240919103 := rfl
  have hBridge36 : (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) = N3.frac (29315488311863433929601) (5618042014590234190324609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G009082P00LogY ^ 2) = (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogY) := pow_two q11EdgeS002G009082P00LogY
  have hBridge38 : (q11EdgeS002G009082P00LogY ^ 2) = N3.frac (29315488311863433929601) (5618042014590234190324609) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5618042014590234190324609 - (29315488311863433929601 : Int) * 1) * (5618042014590234190324609 : Int) = (5588726526278370756395008 : Int) * 1 * 5618042014590234190324609 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G009082P00LogY ^ 2)) = N3.frac (5588726526278370756395008) (5618042014590234190324609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (74525069188427680756286782002925865068132320182301787482591899368899010756744714635999535963099037896276972014384125575840085473847834415651552206496075283554623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5618042014590234190324609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (74136190146750824457375421429803146097849066666968202379320914918157327079606997129580958427270944999496800960927945865175555743891674847607164520170879373541376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5588726526278370756395008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (108675428790409051227235293195752352158305060361512052054595742654197657068611953443119003709755767104570212986924622680998899794795894687520121151 : Int) * 5618042014590234190324609 * (74136190146750824457375421429803146097849066666968202379320914918157327079606997129580958427270944999496800960927945865175555743891674847607164520170879373541376 : Int) = (108675428790409051227235293195752352158305060361512052054595742654197657068611953443119003709755767104570212986924622680998899794795894687520121151 : Int) * 74525069188427680756286782002925865068132320182301787482591899368899010756744714635999535963099037896276972014384125575840085473847834415651552206496075283554623 * (5588726526278370756395008 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogP6) / ((1 : Rat) - (q11EdgeS002G009082P00LogY ^ 2))) = N3.frac (108675428790409051227235293195752352158305060361512052054595742654197657068611953443119003709755767104570212986924622680998899794795894687520121151) (74136190146750824457375421429803146097849066666968202379320914918157327079606997129580958427270944999496800960927945865175555743891674847607164520170879373541376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (74136190146750824457375421429803146097849066666968202379320914918157327079606997129580958427270944999496800960927945865175555743891674847607164520170879373541376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37068095073375412228687710714901573048924533333484101189660457459078663539803498564790479213635472499748400480463972932587777871945837423803582260085439686770688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (108675428790409051227235293195752352158305060361512052054595742654197657068611953443119003709755767104570212986924622680998899794795894687520121151 : Int) * (37068095073375412228687710714901573048924533333484101189660457459078663539803498564790479213635472499748400480463972932587777871945837423803582260085439686770688 : Int) = (108675428790409051227235293195752352158305060361512052054595742654197657068611953443119003709755767104570212986924622680998899794795894687520121151 : Int) * 1 * 74136190146750824457375421429803146097849066666968202379320914918157327079606997129580958427270944999496800960927945865175555743891674847607164520170879373541376 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogP6) / ((1 : Rat) - (q11EdgeS002G009082P00LogY ^ 2)))) = N3.frac (108675428790409051227235293195752352158305060361512052054595742654197657068611953443119003709755767104570212986924622680998899794795894687520121151) (37068095073375412228687710714901573048924533333484101189660457459078663539803498564790479213635472499748400480463972932587777871945837423803582260085439686770688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G009082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G009082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G009082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G009082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((19855145177 : Int) * 1099511627776 - (1270729291327 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G009082P00LogUp - q11EdgeS002G009082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1270729291327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1270729291327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1270729291327 : Int) = (1 : Int) * 1099511627776 * (1270729291327 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G009082P00LogUp - q11EdgeS002G009082P00LogDown) / q11EdgeS002G009082P00LogDown) = N3.frac (1) (1270729291327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (464285851693691417580139143848097717761012881515922276284514003744813758482449129398703624268479523016350991983545397736230582284644271645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (37068095073375412228687710714901573048924533333484101189660457459078663539803498564790479213635472499748400480463972932587777871945837423803582260085439686770688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1297383327568139428004069875021555056712358666671943541638116011067753223893122449767666772477241537491194016816239052640572225518104309833125379102990389036974080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((67193711537226003940053180785161449611852231843404397193535027904698589279971635542804235989019773590461797301955858498664499768467413176 : Int) * 37068095073375412228687710714901573048924533333484101189660457459078663539803498564790479213635472499748400480463972932587777871945837423803582260085439686770688 - (108675428790409051227235293195752352158305060361512052054595742654197657068611953443119003709755767104570212986924622680998899794795894687520121151 : Int) * 464285851693691417580139143848097717761012881515922276284514003744813758482449129398703624268479523016350991983545397736230582284644271645) * (1297383327568139428004069875021555056712358666671943541638116011067753223893122449767666772477241537491194016816239052640572225518104309833125379102990389036974080 : Int) = (187763639033592180851172987568833773073784931288488608806569071186991746199353426401129009729583778209013140995127512894082543472260131002539018177541065295672419 : Int) * 464285851693691417580139143848097717761012881515922276284514003744813758482449129398703624268479523016350991983545397736230582284644271645 * 37068095073375412228687710714901573048924533333484101189660457459078663539803498564790479213635472499748400480463972932587777871945837423803582260085439686770688 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogP6) / ((1 : Rat) - (q11EdgeS002G009082P00LogY ^ 2))))) = N3.frac (187763639033592180851172987568833773073784931288488608806569071186991746199353426401129009729583778209013140995127512894082543472260131002539018177541065295672419) (1297383327568139428004069875021555056712358666671943541638116011067753223893122449767666772477241537491194016816239052640572225518104309833125379102990389036974080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G009082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1297383327568139428004069875021555056712358666671943541638116011067753223893122449767666772477241537491194016816239052640572225518104309833125379102990389036974080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (123728115803541128921896922590404039069400660197443346179782487017417261494934315659300496337627557515258218461631684555108282615480833991348779592799223808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((187763639033592180851172987568833773073784931288488608806569071186991746199353426401129009729583778209013140995127512894082543472260131002539018177541065295672419 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1297383327568139428004069875021555056712358666671943541638116011067753223893122449767666772477241537491194016816239052640572225518104309833125379102990389036974080) * (123728115803541128921896922590404039069400660197443346179782487017417261494934315659300496337627557515258218461631684555108282615480833991348779592799223808000000000000000000000 : Int) = (189430125260568981472209826344165137141425535654404566151897472616818905264926535826787588283637749800169130399277472238478382301596121313785144253774619372157495133281718421747 : Int) * 1297383327568139428004069875021555056712358666671943541638116011067753223893122449767666772477241537491194016816239052640572225518104309833125379102990389036974080 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogP6) / ((1 : Rat) - (q11EdgeS002G009082P00LogY ^ 2))))) + ((q11EdgeS002G009082P00LogK : Rat) * L2.lo)) = N3.frac (189430125260568981472209826344165137141425535654404566151897472616818905264926535826787588283637749800169130399277472238478382301596121313785144253774619372157495133281718421747) (123728115803541128921896922590404039069400660197443346179782487017417261494934315659300496337627557515258218461631684555108282615480833991348779592799223808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (464285851693691417580139143848097717761012881515922276284514003744813758482449129398703624268479523016350991983545397736230582284644271645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (37068095073375412228687710714901573048924533333484101189660457459078663539803498564790479213635472499748400480463972932587777871945837423803582260085439686770688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1297383327568139428004069875021555056712358666671943541638116011067753223893122449767666772477241537491194016816239052640572225518104309833125379102990389036974080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((67193711537226003940053180785161449611852231843404397193535027904698589279971635542804235989019773590461797301955858498664499768467413176 : Int) * 37068095073375412228687710714901573048924533333484101189660457459078663539803498564790479213635472499748400480463972932587777871945837423803582260085439686770688 + (108675428790409051227235293195752352158305060361512052054595742654197657068611953443119003709755767104570212986924622680998899794795894687520121151 : Int) * 464285851693691417580139143848097717761012881515922276284514003744813758482449129398703624268479523016350991983545397736230582284644271645) * (1297383327568139428004069875021555056712358666671943541638116011067753223893122449767666772477241537491194016816239052640572225518104309833125379102990389036974080 : Int) = (187763639033599788131188316202419679544308633953139690160794377030635567901339220237123812566324796539272823898824832808991628195847800925524653890169191704152989 : Int) * 464285851693691417580139143848097717761012881515922276284514003744813758482449129398703624268479523016350991983545397736230582284644271645 * 37068095073375412228687710714901573048924533333484101189660457459078663539803498564790479213635472499748400480463972932587777871945837423803582260085439686770688 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogP6) / ((1 : Rat) - (q11EdgeS002G009082P00LogY ^ 2))))) = N3.frac (187763639033599788131188316202419679544308633953139690160794377030635567901339220237123812566324796539272823898824832808991628195847800925524653890169191704152989) (1297383327568139428004069875021555056712358666671943541638116011067753223893122449767666772477241537491194016816239052640572225518104309833125379102990389036974080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1297383327568139428004069875021555056712358666671943541638116011067753223893122449767666772477241537491194016816239052640572225518104309833125379102990389036974080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1270729291327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1297383327568139428004069875021555056712358666671943541638116011067753223893122449767666772477241537491194016816239052640572225518104309833125379102990389036974080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((187763639033599788131188316202419679544308633953139690160794377030635567901339220237123812566324796539272823898824832808991628195847800925524653890169191704152989 : Int) * 1270729291327 + (1 : Int) * 1297383327568139428004069875021555056712358666671943541638116011067753223893122449767666772477241537491194016816239052640572225518104309833125379102990389036974080) * (1297383327568139428004069875021555056712358666671943541638116011067753223893122449767666772477241537491194016816239052640572225518104309833125379102990389036974080 : Int) = (187763639034620763516286510556607239010270627829412733959806528879554538288456274507737808905909361895320077134025297082310788850392913391561176954340207446576029 : Int) * 1297383327568139428004069875021555056712358666671943541638116011067753223893122449767666772477241537491194016816239052640572225518104309833125379102990389036974080 * 1270729291327 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogP6) / ((1 : Rat) - (q11EdgeS002G009082P00LogY ^ 2))))) + ((q11EdgeS002G009082P00LogUp - q11EdgeS002G009082P00LogDown) / q11EdgeS002G009082P00LogDown)) = N3.frac (187763639034620763516286510556607239010270627829412733959806528879554538288456274507737808905909361895320077134025297082310788850392913391561176954340207446576029) (1297383327568139428004069875021555056712358666671943541638116011067753223893122449767666772477241537491194016816239052640572225518104309833125379102990389036974080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G009082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1297383327568139428004069875021555056712358666671943541638116011067753223893122449767666772477241537491194016816239052640572225518104309833125379102990389036974080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (123728115803541128921896922590404039069400660197443346179782487017417261494934315659300496337627557515258218461631684555108282615480833991348779592799223808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((187763639034620763516286510556607239010270627829412733959806528879554538288456274507737808905909361895320077134025297082310788850392913391561176954340207446576029 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1297383327568139428004069875021555056712358666671943541638116011067753223893122449767666772477241537491194016816239052640572225518104309833125379102990389036974080) * (123728115803541128921896922590404039069400660197443346179782487017417261494934315659300496337627557515258218461631684555108282615480833991348779592799223808000000000000000000000 : Int) = (189430125260667074759459228356313969919640356162500043758352529286617439579309001201614430174364967339559910818040849167114039937453251411584760421590338096462634747215852025613 : Int) * 1297383327568139428004069875021555056712358666671943541638116011067753223893122449767666772477241537491194016816239052640572225518104309833125379102990389036974080 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogP6) / ((1 : Rat) - (q11EdgeS002G009082P00LogY ^ 2))))) + ((q11EdgeS002G009082P00LogUp - q11EdgeS002G009082P00LogDown) / q11EdgeS002G009082P00LogDown)) + ((q11EdgeS002G009082P00LogK : Rat) * L2.hi)) = N3.frac (189430125260667074759459228356313969919640356162500043758352529286617439579309001201614430174364967339559910818040849167114039937453251411584760421590338096462634747215852025613) (123728115803541128921896922590404039069400660197443346179782487017417261494934315659300496337627557515258218461631684555108282615480833991348779592799223808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (123728115803541128921896922590404039069400660197443346179782487017417261494934315659300496337627557515258218461631684555108282615480833991348779592799223808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1683373451720 : Int) * 123728115803541128921896922590404039069400660197443346179782487017417261494934315659300496337627557515258218461631684555108282615480833991348779592799223808000000000000000000000 ≤ (189430125260568981472209826344165137141425535654404566151897472616818905264926535826787588283637749800169130399277472238478382301596121313785144253774619372157495133281718421747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40865374204666200441206140432340240250067535912541738663157600612285681895279138154528259252725506561221102365174321031939685126771904854779139505948057273380294677529647644672 rfl
  have hInt114 : (189430125260568981472209826344165137141425535654404566151897472616818905264926535826787588283637749800169130399277472238478382301596121313785144253774619372157495133281718421747 : Int) * 1099511627776 < ((1683373451720 : Int)+1) * 123728115803541128921896922590404039069400660197443346179782487017417261494934315659300496337627557515258218461631684555108282615480833991348779592799223808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82862741598874928480690782158063798819333124284901607516624886405131579599655177504772237084902050954037116096457363523168597488708929136569640086851166534619705322470352355327 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogP6) / ((1 : Rat) - (q11EdgeS002G009082P00LogY ^ 2))))) + ((q11EdgeS002G009082P00LogK : Rat) * L2.lo))) = N3.frac (1683373451720) 1099511627776 := root129_rdn_cert (1683373451720 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (123728115803541128921896922590404039069400660197443346179782487017417261494934315659300496337627557515258218461631684555108282615480833991348779592799223808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1683373451722 : Int)-1) * 123728115803541128921896922590404039069400660197443346179782487017417261494934315659300496337627557515258218461631684555108282615480833991348779592799223808000000000000000000000 < (189430125260667074759459228356313969919640356162500043758352529286617439579309001201614430174364967339559910818040849167114039937453251411584760421590338096462634747215852025613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24991968338613823579682073395337889444392844412654076479887315580525052908163723906096240037912326647470383682377950514348381318749119406498436873255064905039744712496474226687 rfl
  have hInt118 : (189430125260667074759459228356313969919640356162500043758352529286617439579309001201614430174364967339559910818040849167114039937453251411584760421590338096462634747215852025613 : Int) * 1099511627776 ≤ (1683373451722 : Int) * 123728115803541128921896922590404039069400660197443346179782487017417261494934315659300496337627557515258218461631684555108282615480833991348779592799223808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98736147464927305342214849195066149625007815784789269699895171436892208586770591753204256299715230867787834779253734040759901296731714584850342719544158902960255287503525773312 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogP6) / ((1 : Rat) - (q11EdgeS002G009082P00LogY ^ 2))))) + ((q11EdgeS002G009082P00LogUp - q11EdgeS002G009082P00LogDown) / q11EdgeS002G009082P00LogDown)) + ((q11EdgeS002G009082P00LogK : Rat) * L2.hi))) = N3.frac (1683373451722) 1099511627776 := root129_rup_cert (1683373451722 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G009082P00LogPositive.lo = N3.frac (210421681465) (137438953472) := rfl
  have hBridge121 : q11EdgeS002G009082P00LogPositive.hi = N3.frac (841686725861) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1683373451720 : Int) * 137438953472 = (210421681465 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogP6) / ((1 : Rat) - (q11EdgeS002G009082P00LogY ^ 2))))) + ((q11EdgeS002G009082P00LogK : Rat) * L2.lo))) = q11EdgeS002G009082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1683373451722 : Int) * 549755813888 = (841686725861 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G009082P00LogY * q11EdgeS002G009082P00LogP6) / ((1 : Rat) - (q11EdgeS002G009082P00LogY ^ 2))))) + ((q11EdgeS002G009082P00LogUp - q11EdgeS002G009082P00LogDown) / q11EdgeS002G009082P00LogDown)) + ((q11EdgeS002G009082P00LogK : Rat) * L2.hi))) = q11EdgeS002G009082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G009082P00LogValue : QI := ⟨((210421681465 : Rat) / 137438953472), ((841686725861 : Rat) / 549755813888)⟩
theorem q11EdgeS002G009082P00LogValue_exact : logI q11EdgeS002G009082P00LogArgument = q11EdgeS002G009082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G009082P00LogArgument q11EdgeS002G009082P00LogK q11EdgeS002G009082P00LogPositive q11EdgeS002G009082P00LogValue q11EdgeS002G009082P00LogK_exact q11EdgeS002G009082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P00LogArgument = N3.frac (455731925309986820537585464226719950844321) (98581687391410157710469410639008025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98581687391410157710469410639008025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98581687391410157710469410639008024999999 rfl
  have hInt7 : (0 : Int) * 98581687391410157710469410639008025000000 < (455731925309986820537585464226719950844321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 455731925309986820537585464226719950844320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G009082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082P00LogPositive.lo = N3.frac (210421681465) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G009082P00LogPositive.hi = N3.frac (841686725861) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G009082P00LogValue.lo = N3.frac (210421681465) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G009082P00LogValue.hi = N3.frac (841686725861) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (210421681465 : Int) * 137438953472 = (210421681465 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G009082P00LogPositive.lo = q11EdgeS002G009082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (841686725861 : Int) * 549755813888 = (841686725861 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G009082P00LogPositive.hi = q11EdgeS002G009082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G009082P00AtanMagnitude : Rat := ((673283821200389256111 : Rat) / 49201843662500000000)
def q11EdgeS002G009082P00AtanReduced : Rat := ((49201843662500000000 : Rat) / 673283821200389256111)
def q11EdgeS002G009082P00AtanRatio : Rat := ((49201843662500000000 : Rat) / 673283821200389256111)
def q11EdgeS002G009082P00AtanDown : Rat := ((80349471517 : Rat) / 1099511627776)
def q11EdgeS002G009082P00AtanUp : Rat := ((40174735759 : Rat) / 549755813888)
def q11EdgeS002G009082P00AtanIndex : Nat := 0
theorem q11EdgeS002G009082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G009082P00AtanArgument = q11EdgeS002G009082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G009082P00AtanArgument = N3.frac (673283821200389256111) (49201843662500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt5 : (0 : Int) * 49201843662500000000 ≤ (673283821200389256111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673283821200389256111 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G009082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G009082P00AtanMagnitude = N3.frac (673283821200389256111) (49201843662500000000) := rfl
  have hInt8 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (673283821200389256111 : Int) * 49201843662500000000 = (673283821200389256111 : Int) * 49201843662500000000 := rfl
  have hBridge11 : q11EdgeS002G009082P00AtanArgument = q11EdgeS002G009082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G009082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G009082P00AtanMagnitude = q11EdgeS002G009082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G009082P00AtanMagnitude = N3.frac (673283821200389256111) (49201843662500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt5 : (1 : Int) * 49201843662500000000 < (673283821200389256111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 624081977537889256110 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G009082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (673283821200389256111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (673283821200389256111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 49201843662500000000 * (673283821200389256111 : Int) = (49201843662500000000 : Int) * 1 * (673283821200389256111 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G009082P00AtanMagnitude) = N3.frac (49201843662500000000) (673283821200389256111) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G009082P00AtanReduced = N3.frac (49201843662500000000) (673283821200389256111) := rfl
  have hInt14 : (673283821200389256111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (673283821200389256111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (49201843662500000000 : Int) * 673283821200389256111 = (49201843662500000000 : Int) * 673283821200389256111 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G009082P00AtanMagnitude) = q11EdgeS002G009082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G009082P00AtanIndex_exact : atIdx q11EdgeS002G009082P00AtanReduced = q11EdgeS002G009082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G009082P00AtanReduced = N3.frac (49201843662500000000) (673283821200389256111) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (673283821200389256111 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 673283821200389256110 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (49201843662500000000 : Int) * 8 < (1 : Int) * 673283821200389256111 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279669071900389256110 rfl
  have hBridge13 : q11EdgeS002G009082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G009082P00AtanIndex]
theorem q11EdgeS002G009082P00AtanRatio_exact : (q11EdgeS002G009082P00AtanReduced - (q11EdgeS002G009082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G009082P00AtanReduced * ((q11EdgeS002G009082P00AtanIndex : Rat) / 4)) = q11EdgeS002G009082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G009082P00AtanReduced = N3.frac (49201843662500000000) (673283821200389256111) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G009082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G009082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G009082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G009082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (673283821200389256111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (673283821200389256111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((49201843662500000000 : Int) * 1 - (0 : Int) * 673283821200389256111) * (673283821200389256111 : Int) = (49201843662500000000 : Int) * 673283821200389256111 * 1 := rfl
  have hBridge16 : (q11EdgeS002G009082P00AtanReduced - ((q11EdgeS002G009082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (49201843662500000000) (673283821200389256111) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (673283821200389256111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49201843662500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 673283821200389256111 * 1 := rfl
  have hBridge22 : (q11EdgeS002G009082P00AtanReduced * ((q11EdgeS002G009082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G009082P00AtanReduced * ((q11EdgeS002G009082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (673283821200389256111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (673283821200389256111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (49201843662500000000 : Int) * 1 * (673283821200389256111 : Int) = (49201843662500000000 : Int) * 673283821200389256111 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082P00AtanReduced - ((q11EdgeS002G009082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082P00AtanReduced * ((q11EdgeS002G009082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (49201843662500000000) (673283821200389256111) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G009082P00AtanRatio = N3.frac (49201843662500000000) (673283821200389256111) := rfl
  have hInt35 : (673283821200389256111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (673283821200389256111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (49201843662500000000 : Int) * 673283821200389256111 = (49201843662500000000 : Int) * 673283821200389256111 := rfl
  have hBridge38 : ((q11EdgeS002G009082P00AtanReduced - ((q11EdgeS002G009082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082P00AtanReduced * ((q11EdgeS002G009082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G009082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G009082P00AtanDown_exact : rdn q11EdgeS002G009082P00AtanRatio = q11EdgeS002G009082P00AtanDown := by
  have hBridge1 : q11EdgeS002G009082P00AtanRatio = N3.frac (49201843662500000000) (673283821200389256111) := rfl
  have hInt2 : 0 < (673283821200389256111 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (80349471517 : Int) * 673283821200389256111 ≤ (49201843662500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 538047286396387309613 rfl
  have hInt4 : (49201843662500000000 : Int) * 1099511627776 < ((80349471517 : Int)+1) * 673283821200389256111 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135236534804001946497 rfl
  have hBridge5 : (rdn q11EdgeS002G009082P00AtanRatio) = N3.frac (80349471517) 1099511627776 := root129_rdn_cert (80349471517 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082P00AtanDown = N3.frac (80349471517) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80349471517 : Int) * 1099511627776 = (80349471517 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G009082P00AtanRatio) = q11EdgeS002G009082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G009082P00AtanUp_exact : rup q11EdgeS002G009082P00AtanRatio = q11EdgeS002G009082P00AtanUp := by
  have hBridge1 : q11EdgeS002G009082P00AtanRatio = N3.frac (49201843662500000000) (673283821200389256111) := rfl
  have hInt2 : 0 < (673283821200389256111 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((80349471518 : Int)-1) * 673283821200389256111 < (49201843662500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 538047286396387309612 rfl
  have hInt4 : (49201843662500000000 : Int) * 1099511627776 ≤ (80349471518 : Int) * 673283821200389256111 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135236534804001946498 rfl
  have hBridge5 : (rup q11EdgeS002G009082P00AtanRatio) = N3.frac (80349471518) 1099511627776 := root129_rup_cert (80349471518 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082P00AtanUp = N3.frac (40174735759) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80349471518 : Int) * 549755813888 = (40174735759 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G009082P00AtanRatio) = q11EdgeS002G009082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G009082P00AtanH0 : Rat := ((1275945600535527199553609701559197783839095813218339070861981605883162574706631349922951800663893008100235361625234001183499 : Rat) / (495 * 2 ^ 400))
def q11EdgeS002G009082P00AtanH1 : Rat := ((351312874472184238511616635009844267994570758472694521642614897445057158334677291623753992794266189 : Rat) / (495 * 2 ^ 320))
def q11EdgeS002G009082P00AtanH2 : Rat := ((174253393360054686347332470333977962388024506769469131900712292659756735259 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G009082P00AtanH3 : Rat := ((144090312932676869791035349123056026342333063703919 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G009082P00AtanH4 : Rat := ((13240079677603370173236335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G009082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082P00AtanP1 : Rat := ((6456037573061194281289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G009082P00AtanP2 : Rat := ((41680421144777875487512774483256477255501521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G009082P00AtanP3 : Rat := ((269090364971700240302275685087386151285846959024552923798841340569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G009082P00AtanP4 : Rat := ((1737257506806046624570858597358127133721352921277854333427479337255566878484061233313441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G009082P00AtanP5 : Rat := ((11215799738022450456362204154524185412134826996254306537438995363409207236953677060747399706933175966058505449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G009082P00AtanP6 : Rat := ((72409624520602839667855025260528534098660930653736302265967822245172304787862482970364053759528015755335668828562353776077045243761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G009082P00AtanH6_exact : hsum (-q11EdgeS002G009082P00AtanDown ^ 2) 6 0 = q11EdgeS002G009082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G009082P00AtanDown = N3.frac (80349471517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80349471517 : Int) * (80349471517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6456037573061194281289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P00AtanDown ^ 2) = (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) := pow_two q11EdgeS002G009082P00AtanDown
  have hBridge8 : (q11EdgeS002G009082P00AtanDown ^ 2) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P00AtanDown ^ 2)) = N3.frac (-6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G009082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G009082P00AtanH5_exact : hsum (-q11EdgeS002G009082P00AtanDown ^ 2) 5 1 = q11EdgeS002G009082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G009082P00AtanDown = N3.frac (80349471517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80349471517 : Int) * (80349471517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6456037573061194281289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P00AtanDown ^ 2) = (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) := pow_two q11EdgeS002G009082P00AtanDown
  have hBridge8 : (q11EdgeS002G009082P00AtanDown ^ 2) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P00AtanDown ^ 2)) = N3.frac (-6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6456037573061194281289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P00AtanDown ^ 2)) * q11EdgeS002G009082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082P00AtanDown ^ 2)) * q11EdgeS002G009082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082P00AtanDown ^ 2)) * q11EdgeS002G009082P00AtanH6)) = q11EdgeS002G009082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P00AtanDown ^ 2) 5 0 q11EdgeS002G009082P00AtanH6 q11EdgeS002G009082P00AtanH5 q11EdgeS002G009082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7e709b3c56a899e6 : q11EdgeS002G009082P00AtanH4 = N3.frac (13240079677603370173236335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G009082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P00AtanH4_exact : hsum (-q11EdgeS002G009082P00AtanDown ^ 2) 4 2 = q11EdgeS002G009082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G009082P00AtanDown = N3.frac (80349471517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80349471517 : Int) * (80349471517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6456037573061194281289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P00AtanDown ^ 2) = (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) := pow_two q11EdgeS002G009082P00AtanDown
  have hBridge8 : (q11EdgeS002G009082P00AtanDown ^ 2) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P00AtanDown ^ 2)) = N3.frac (-6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P00AtanH4 = N3.frac (13240079677603370173236335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e709b3c56a899e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6456037573061194281289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6456037573061194281289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P00AtanDown ^ 2)) * q11EdgeS002G009082P00AtanH5) = N3.frac (-6456037573061194281289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6456037573061194281289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13240079677603370173236335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082P00AtanDown ^ 2)) * q11EdgeS002G009082P00AtanH5)) = N3.frac (13240079677603370173236335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13240079677603370173236335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13240079677603370173236335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082P00AtanDown ^ 2)) * q11EdgeS002G009082P00AtanH5)) = q11EdgeS002G009082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P00AtanDown ^ 2) 4 1 q11EdgeS002G009082P00AtanH5 q11EdgeS002G009082P00AtanH4 q11EdgeS002G009082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1182d460313a38a4 : q11EdgeS002G009082P00AtanH3 = N3.frac (144090312932676869791035349123056026342333063703919) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G009082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P00AtanH3_exact : hsum (-q11EdgeS002G009082P00AtanDown ^ 2) 3 3 = q11EdgeS002G009082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G009082P00AtanDown = N3.frac (80349471517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80349471517 : Int) * (80349471517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6456037573061194281289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P00AtanDown ^ 2) = (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) := pow_two q11EdgeS002G009082P00AtanDown
  have hBridge8 : (q11EdgeS002G009082P00AtanDown ^ 2) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P00AtanDown ^ 2)) = N3.frac (-6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P00AtanH3 = N3.frac (144090312932676869791035349123056026342333063703919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1182d460313a38a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P00AtanH4 = N3.frac (13240079677603370173236335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e709b3c56a899e6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6456037573061194281289 : Int) * (13240079677603370173236335 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-85478451868931301589921330836570371943465435815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P00AtanDown ^ 2)) * q11EdgeS002G009082P00AtanH4) = N3.frac (-85478451868931301589921330836570371943465435815) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-85478451868931301589921330836570371943465435815 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144090312932676869791035349123056026342333063703919 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082P00AtanDown ^ 2)) * q11EdgeS002G009082P00AtanH4)) = N3.frac (144090312932676869791035349123056026342333063703919) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144090312932676869791035349123056026342333063703919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144090312932676869791035349123056026342333063703919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082P00AtanDown ^ 2)) * q11EdgeS002G009082P00AtanH4)) = q11EdgeS002G009082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P00AtanDown ^ 2) 3 2 q11EdgeS002G009082P00AtanH4 q11EdgeS002G009082P00AtanH3 q11EdgeS002G009082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e430278e877cfa4b : q11EdgeS002G009082P00AtanH2 = N3.frac (174253393360054686347332470333977962388024506769469131900712292659756735259) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G009082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P00AtanH2_exact : hsum (-q11EdgeS002G009082P00AtanDown ^ 2) 2 4 = q11EdgeS002G009082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G009082P00AtanDown = N3.frac (80349471517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80349471517 : Int) * (80349471517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6456037573061194281289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P00AtanDown ^ 2) = (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) := pow_two q11EdgeS002G009082P00AtanDown
  have hBridge8 : (q11EdgeS002G009082P00AtanDown ^ 2) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P00AtanDown ^ 2)) = N3.frac (-6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P00AtanH2 = N3.frac (174253393360054686347332470333977962388024506769469131900712292659756735259) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e430278e877cfa4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P00AtanH3 = N3.frac (144090312932676869791035349123056026342333063703919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1182d460313a38a4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6456037573061194281289 : Int) * (144090312932676869791035349123056026342333063703919 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-132893210601072456282796447914194135779279804243428990665344253642524513 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P00AtanDown ^ 2)) * q11EdgeS002G009082P00AtanH3) = N3.frac (-132893210601072456282796447914194135779279804243428990665344253642524513) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-132893210601072456282796447914194135779279804243428990665344253642524513 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174253393360054686347332470333977962388024506769469131900712292659756735259 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082P00AtanDown ^ 2)) * q11EdgeS002G009082P00AtanH3)) = N3.frac (174253393360054686347332470333977962388024506769469131900712292659756735259) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174253393360054686347332470333977962388024506769469131900712292659756735259 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174253393360054686347332470333977962388024506769469131900712292659756735259 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082P00AtanDown ^ 2)) * q11EdgeS002G009082P00AtanH3)) = q11EdgeS002G009082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P00AtanDown ^ 2) 2 3 q11EdgeS002G009082P00AtanH3 q11EdgeS002G009082P00AtanH2 q11EdgeS002G009082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7eb0c79746b98b9c : q11EdgeS002G009082P00AtanH1 = N3.frac (351312874472184238511616635009844267994570758472694521642614897445057158334677291623753992794266189) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G009082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P00AtanH1_exact : hsum (-q11EdgeS002G009082P00AtanDown ^ 2) 1 5 = q11EdgeS002G009082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G009082P00AtanDown = N3.frac (80349471517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80349471517 : Int) * (80349471517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6456037573061194281289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P00AtanDown ^ 2) = (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) := pow_two q11EdgeS002G009082P00AtanDown
  have hBridge8 : (q11EdgeS002G009082P00AtanDown ^ 2) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P00AtanDown ^ 2)) = N3.frac (-6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P00AtanH1 = N3.frac (351312874472184238511616635009844267994570758472694521642614897445057158334677291623753992794266189) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7eb0c79746b98b9c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P00AtanH2 = N3.frac (174253393360054686347332470333977962388024506769469131900712292659756735259) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e430278e877cfa4b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-6456037573061194281289 : Int) * (174253393360054686347332470333977962388024506769469131900712292659756735259 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1124986454765925083561946508131830914875487716153185398646967845609096419128399130034751550268851 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P00AtanDown ^ 2)) * q11EdgeS002G009082P00AtanH2) = N3.frac (-1124986454765925083561946508131830914875487716153185398646967845609096419128399130034751550268851) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1124986454765925083561946508131830914875487716153185398646967845609096419128399130034751550268851 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351312874472184238511616635009844267994570758472694521642614897445057158334677291623753992794266189 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082P00AtanDown ^ 2)) * q11EdgeS002G009082P00AtanH2)) = N3.frac (351312874472184238511616635009844267994570758472694521642614897445057158334677291623753992794266189) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351312874472184238511616635009844267994570758472694521642614897445057158334677291623753992794266189 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351312874472184238511616635009844267994570758472694521642614897445057158334677291623753992794266189 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082P00AtanDown ^ 2)) * q11EdgeS002G009082P00AtanH2)) = q11EdgeS002G009082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P00AtanDown ^ 2) 1 4 q11EdgeS002G009082P00AtanH2 q11EdgeS002G009082P00AtanH1 q11EdgeS002G009082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1c2c7d8b1ad2eb3b : q11EdgeS002G009082P00AtanH0 = N3.frac (1275945600535527199553609701559197783839095813218339070861981605883162574706631349922951800663893008100235361625234001183499) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G009082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P00AtanH0_exact : hsum (-q11EdgeS002G009082P00AtanDown ^ 2) 0 6 = q11EdgeS002G009082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G009082P00AtanDown = N3.frac (80349471517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80349471517 : Int) * (80349471517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6456037573061194281289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P00AtanDown ^ 2) = (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) := pow_two q11EdgeS002G009082P00AtanDown
  have hBridge8 : (q11EdgeS002G009082P00AtanDown ^ 2) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P00AtanDown ^ 2)) = N3.frac (-6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P00AtanH0 = N3.frac (1275945600535527199553609701559197783839095813218339070861981605883162574706631349922951800663893008100235361625234001183499) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1c2c7d8b1ad2eb3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P00AtanH1 = N3.frac (351312874472184238511616635009844267994570758472694521642614897445057158334677291623753992794266189) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7eb0c79746b98b9c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-6456037573061194281289 : Int) * (351312874472184238511616635009844267994570758472694521642614897445057158334677291623753992794266189 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-2268089117492552326070288582293093954108554232126567989194775604457998191705041418722649209775218460536708501276008037621 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P00AtanDown ^ 2)) * q11EdgeS002G009082P00AtanH1) = N3.frac (-2268089117492552326070288582293093954108554232126567989194775604457998191705041418722649209775218460536708501276008037621) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-2268089117492552326070288582293093954108554232126567989194775604457998191705041418722649209775218460536708501276008037621 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1275945600535527199553609701559197783839095813218339070861981605883162574706631349922951800663893008100235361625234001183499 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082P00AtanDown ^ 2)) * q11EdgeS002G009082P00AtanH1)) = N3.frac (1275945600535527199553609701559197783839095813218339070861981605883162574706631349922951800663893008100235361625234001183499) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1275945600535527199553609701559197783839095813218339070861981605883162574706631349922951800663893008100235361625234001183499 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1275945600535527199553609701559197783839095813218339070861981605883162574706631349922951800663893008100235361625234001183499 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082P00AtanDown ^ 2)) * q11EdgeS002G009082P00AtanH1)) = q11EdgeS002G009082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P00AtanDown ^ 2) 0 5 q11EdgeS002G009082P00AtanH1 q11EdgeS002G009082P00AtanH0 q11EdgeS002G009082P00AtanH1_exact hBridge33
theorem q11EdgeS002G009082P00AtanP0_exact : (q11EdgeS002G009082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G009082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G009082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_31726bd66fb2e2be : q11EdgeS002G009082P00AtanP1 = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G009082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P00AtanP1_exact : (q11EdgeS002G009082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G009082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G009082P00AtanP1 = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_31726bd66fb2e2be
  have hBridge2 : q11EdgeS002G009082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082P00AtanDown = N3.frac (80349471517) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80349471517 : Int) * (80349471517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6456037573061194281289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P00AtanDown ^ 2) = (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) := pow_two q11EdgeS002G009082P00AtanDown
  have hBridge10 : (q11EdgeS002G009082P00AtanDown ^ 2) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6456037573061194281289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6456037573061194281289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P00AtanP0 * (q11EdgeS002G009082P00AtanDown ^ 2)) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6456037573061194281289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6456037573061194281289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P00AtanP0 * (q11EdgeS002G009082P00AtanDown ^ 2)) = q11EdgeS002G009082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P00AtanDown ^ 2) 0 q11EdgeS002G009082P00AtanP0 q11EdgeS002G009082P00AtanP1 q11EdgeS002G009082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_20d4e416fa847f04 : q11EdgeS002G009082P00AtanP2 = N3.frac (41680421144777875487512774483256477255501521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G009082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P00AtanP2_exact : (q11EdgeS002G009082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G009082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G009082P00AtanP2 = N3.frac (41680421144777875487512774483256477255501521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20d4e416fa847f04
  have hBridge2 : q11EdgeS002G009082P00AtanP1 = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_31726bd66fb2e2be
  have hBridge3 : q11EdgeS002G009082P00AtanDown = N3.frac (80349471517) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80349471517 : Int) * (80349471517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6456037573061194281289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P00AtanDown ^ 2) = (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) := pow_two q11EdgeS002G009082P00AtanDown
  have hBridge10 : (q11EdgeS002G009082P00AtanDown ^ 2) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6456037573061194281289 : Int) * (6456037573061194281289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (41680421144777875487512774483256477255501521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P00AtanP1 * (q11EdgeS002G009082P00AtanDown ^ 2)) = N3.frac (41680421144777875487512774483256477255501521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41680421144777875487512774483256477255501521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (41680421144777875487512774483256477255501521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P00AtanP1 * (q11EdgeS002G009082P00AtanDown ^ 2)) = q11EdgeS002G009082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P00AtanDown ^ 2) 1 q11EdgeS002G009082P00AtanP1 q11EdgeS002G009082P00AtanP2 q11EdgeS002G009082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d83a1f74293409e3 : q11EdgeS002G009082P00AtanP3 = N3.frac (269090364971700240302275685087386151285846959024552923798841340569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G009082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P00AtanP3_exact : (q11EdgeS002G009082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G009082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G009082P00AtanP3 = N3.frac (269090364971700240302275685087386151285846959024552923798841340569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d83a1f74293409e3
  have hBridge2 : q11EdgeS002G009082P00AtanP2 = N3.frac (41680421144777875487512774483256477255501521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20d4e416fa847f04
  have hBridge3 : q11EdgeS002G009082P00AtanDown = N3.frac (80349471517) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80349471517 : Int) * (80349471517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6456037573061194281289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P00AtanDown ^ 2) = (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) := pow_two q11EdgeS002G009082P00AtanDown
  have hBridge10 : (q11EdgeS002G009082P00AtanDown ^ 2) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41680421144777875487512774483256477255501521 : Int) * (6456037573061194281289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (269090364971700240302275685087386151285846959024552923798841340569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P00AtanP2 * (q11EdgeS002G009082P00AtanDown ^ 2)) = N3.frac (269090364971700240302275685087386151285846959024552923798841340569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (269090364971700240302275685087386151285846959024552923798841340569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (269090364971700240302275685087386151285846959024552923798841340569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P00AtanP2 * (q11EdgeS002G009082P00AtanDown ^ 2)) = q11EdgeS002G009082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P00AtanDown ^ 2) 2 q11EdgeS002G009082P00AtanP2 q11EdgeS002G009082P00AtanP3 q11EdgeS002G009082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fabeeb176784aa34 : q11EdgeS002G009082P00AtanP4 = N3.frac (1737257506806046624570858597358127133721352921277854333427479337255566878484061233313441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G009082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P00AtanP4_exact : (q11EdgeS002G009082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G009082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G009082P00AtanP4 = N3.frac (1737257506806046624570858597358127133721352921277854333427479337255566878484061233313441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fabeeb176784aa34
  have hBridge2 : q11EdgeS002G009082P00AtanP3 = N3.frac (269090364971700240302275685087386151285846959024552923798841340569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d83a1f74293409e3
  have hBridge3 : q11EdgeS002G009082P00AtanDown = N3.frac (80349471517) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80349471517 : Int) * (80349471517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6456037573061194281289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P00AtanDown ^ 2) = (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) := pow_two q11EdgeS002G009082P00AtanDown
  have hBridge10 : (q11EdgeS002G009082P00AtanDown ^ 2) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (269090364971700240302275685087386151285846959024552923798841340569 : Int) * (6456037573061194281289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1737257506806046624570858597358127133721352921277854333427479337255566878484061233313441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P00AtanP3 * (q11EdgeS002G009082P00AtanDown ^ 2)) = N3.frac (1737257506806046624570858597358127133721352921277854333427479337255566878484061233313441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1737257506806046624570858597358127133721352921277854333427479337255566878484061233313441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1737257506806046624570858597358127133721352921277854333427479337255566878484061233313441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P00AtanP3 * (q11EdgeS002G009082P00AtanDown ^ 2)) = q11EdgeS002G009082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P00AtanDown ^ 2) 3 q11EdgeS002G009082P00AtanP3 q11EdgeS002G009082P00AtanP4 q11EdgeS002G009082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3ecc3dc7813b04fe : q11EdgeS002G009082P00AtanP5 = N3.frac (11215799738022450456362204154524185412134826996254306537438995363409207236953677060747399706933175966058505449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G009082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P00AtanP5_exact : (q11EdgeS002G009082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G009082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G009082P00AtanP5 = N3.frac (11215799738022450456362204154524185412134826996254306537438995363409207236953677060747399706933175966058505449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3ecc3dc7813b04fe
  have hBridge2 : q11EdgeS002G009082P00AtanP4 = N3.frac (1737257506806046624570858597358127133721352921277854333427479337255566878484061233313441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fabeeb176784aa34
  have hBridge3 : q11EdgeS002G009082P00AtanDown = N3.frac (80349471517) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80349471517 : Int) * (80349471517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6456037573061194281289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P00AtanDown ^ 2) = (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) := pow_two q11EdgeS002G009082P00AtanDown
  have hBridge10 : (q11EdgeS002G009082P00AtanDown ^ 2) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1737257506806046624570858597358127133721352921277854333427479337255566878484061233313441 : Int) * (6456037573061194281289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (11215799738022450456362204154524185412134826996254306537438995363409207236953677060747399706933175966058505449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P00AtanP4 * (q11EdgeS002G009082P00AtanDown ^ 2)) = N3.frac (11215799738022450456362204154524185412134826996254306537438995363409207236953677060747399706933175966058505449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11215799738022450456362204154524185412134826996254306537438995363409207236953677060747399706933175966058505449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (11215799738022450456362204154524185412134826996254306537438995363409207236953677060747399706933175966058505449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P00AtanP4 * (q11EdgeS002G009082P00AtanDown ^ 2)) = q11EdgeS002G009082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P00AtanDown ^ 2) 4 q11EdgeS002G009082P00AtanP4 q11EdgeS002G009082P00AtanP5 q11EdgeS002G009082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ec5ac2221333614f : q11EdgeS002G009082P00AtanP6 = N3.frac (72409624520602839667855025260528534098660930653736302265967822245172304787862482970364053759528015755335668828562353776077045243761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G009082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P00AtanP6_exact : (q11EdgeS002G009082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G009082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G009082P00AtanP6 = N3.frac (72409624520602839667855025260528534098660930653736302265967822245172304787862482970364053759528015755335668828562353776077045243761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ec5ac2221333614f
  have hBridge2 : q11EdgeS002G009082P00AtanP5 = N3.frac (11215799738022450456362204154524185412134826996254306537438995363409207236953677060747399706933175966058505449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3ecc3dc7813b04fe
  have hBridge3 : q11EdgeS002G009082P00AtanDown = N3.frac (80349471517) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80349471517 : Int) * (80349471517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6456037573061194281289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P00AtanDown ^ 2) = (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanDown) := pow_two q11EdgeS002G009082P00AtanDown
  have hBridge10 : (q11EdgeS002G009082P00AtanDown ^ 2) = N3.frac (6456037573061194281289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11215799738022450456362204154524185412134826996254306537438995363409207236953677060747399706933175966058505449 : Int) * (6456037573061194281289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (72409624520602839667855025260528534098660930653736302265967822245172304787862482970364053759528015755335668828562353776077045243761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P00AtanP5 * (q11EdgeS002G009082P00AtanDown ^ 2)) = N3.frac (72409624520602839667855025260528534098660930653736302265967822245172304787862482970364053759528015755335668828562353776077045243761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72409624520602839667855025260528534098660930653736302265967822245172304787862482970364053759528015755335668828562353776077045243761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (72409624520602839667855025260528534098660930653736302265967822245172304787862482970364053759528015755335668828562353776077045243761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P00AtanP5 * (q11EdgeS002G009082P00AtanDown ^ 2)) = q11EdgeS002G009082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P00AtanDown ^ 2) 5 q11EdgeS002G009082P00AtanP5 q11EdgeS002G009082P00AtanP6 q11EdgeS002G009082P00AtanP5_exact hBridge19
def q11EdgeS002G009082P00AtanSeries : QI := ⟨((1611232408873313800153876927453600216290463995095451717506601027911240700813717559553703961942666429899112758980049843036089972794011119834829220051941238117789 : Rat) / (6435 * 2 ^ 520)), ((1611232408893408011969472682556759900482924749864369323413168366333255838650157834414192520211450312434778074949001933239713905980788109044468823151730756282979 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G009082P00AtanShifted : QI := ⟨((1611232408873313800153876927453600216290463995095451717506601027911240700813717559553703961942666429899112758980049843036089972794011119834829220051941238117789 : Rat) / (6435 * 2 ^ 520)), ((1611232408893408011969472682556759900482924749864369323413168366333255838650157834414192520211450312434778074949001933239713905980788109044468823151730756282979 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G009082P00AtanPositive : QI := ⟨((631021694347839584908204887230542213495395922453646667915739914609085821914979859379244854138710617631316838592344650624316100410552770487716431443351653351705102735057687401 : Rat) / (122737884521484375 * 2 ^ 520)), ((631021694348222851584650527555335282724183002910840796320154842641256509850047488349584361894594667509898591258590935878924658828755884759134274367121317346923852442854419607 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G009082P00AtanValue : QI := ⟨((411725482111 : Rat) / 274877906944), ((823450964223 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_db23a3c08ecd1231 : q11EdgeS002G009082P00AtanSeries.lo = N3.frac (1611232408873313800153876927453600216290463995095451717506601027911240700813717559553703961942666429899112758980049843036089972794011119834829220051941238117789) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bbac8818e142a1f4 : q11EdgeS002G009082P00AtanSeries.hi = N3.frac (1611232408893408011969472682556759900482924749864369323413168366333255838650157834414192520211450312434778074949001933239713905980788109044468823151730756282979) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P00AtanSeries_exact : atser q11EdgeS002G009082P00AtanRatio = q11EdgeS002G009082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G009082P00AtanRatio q11EdgeS002G009082P00AtanDown q11EdgeS002G009082P00AtanUp q11EdgeS002G009082P00AtanH0 q11EdgeS002G009082P00AtanP6 q11EdgeS002G009082P00AtanSeries
    q11EdgeS002G009082P00AtanDown_exact q11EdgeS002G009082P00AtanUp_exact q11EdgeS002G009082P00AtanH0_exact q11EdgeS002G009082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P00AtanDown = N3.frac (80349471517) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G009082P00AtanUp = N3.frac (40174735759) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G009082P00AtanH0 = N3.frac (1275945600535527199553609701559197783839095813218339070861981605883162574706631349922951800663893008100235361625234001183499) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1c2c7d8b1ad2eb3b
  have hBridge7 : q11EdgeS002G009082P00AtanP6 = N3.frac (72409624520602839667855025260528534098660930653736302265967822245172304787862482970364053759528015755335668828562353776077045243761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ec5ac2221333614f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (80349471517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80349471517 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G009082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (80349471517 : Int) * (1275945600535527199553609701559197783839095813218339070861981605883162574706631349922951800663893008100235361625234001183499 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (102521554687470802667111537829965632821948951955220887276273035680087090926270860281653475852007332944685311469902934206553497190897983 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanH0) = N3.frac (102521554687470802667111537829965632821948951955220887276273035680087090926270860281653475852007332944685311469902934206553497190897983) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (80349471517 : Int) * (72409624520602839667855025260528534098660930653736302265967822245172304787862482970364053759528015755335668828562353776077045243761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5818075062974842645561635092656152954926119715403097208548284091926991094309599302740164092671853069296870563314715600789379942811094791455437 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanP6) = N3.frac (5818075062974842645561635092656152954926119715403097208548284091926991094309599302740164092671853069296870563314715600789379942811094791455437) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5818075062974842645561635092656152954926119715403097208548284091926991094309599302740164092671853069296870563314715600789379942811094791455437 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5818075062974842645561635092656152954926119715403097208548284091926991094309599302740164092671853069296870563314715600789379942811094791455437 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanP6) / (13 : Rat)) = N3.frac (5818075062974842645561635092656152954926119715403097208548284091926991094309599302740164092671853069296870563314715600789379942811094791455437) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((102521554687470802667111537829965632821948951955220887276273035680087090926270860281653475852007332944685311469902934206553497190897983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5818075062974842645561635092656152954926119715403097208548284091926991094309599302740164092671853069296870563314715600789379942811094791455437 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1611232408873313800153876927453600216290463995095451717506601027911240700813717559553703961942666429899112758980049843036089972794011119834829220051941238117789 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanH0) - ((q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanP6) / (13 : Rat))) = N3.frac (1611232408873313800153876927453600216290463995095451717506601027911240700813717559553703961942666429899112758980049843036089972794011119834829220051941238117789) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((102521554687470802667111537829965632821948951955220887276273035680087090926270860281653475852007332944685311469902934206553497190897983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5818075062974842645561635092656152954926119715403097208548284091926991094309599302740164092671853069296870563314715600789379942811094791455437 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1611232408873319560048189272547819322309205724686877094365119276977477163614968567274887328445976142661564504114588446937947654362455901320972603035784779000419 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanH0) + ((q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanP6) / (13 : Rat))) = N3.frac (1611232408873319560048189272547819322309205724686877094365119276977477163614968567274887328445976142661564504114588446937947654362455901320972603035784779000419) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((40174735759 : Int) * 1099511627776 - (80349471517 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G009082P00AtanUp - q11EdgeS002G009082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1611232408873319560048189272547819322309205724686877094365119276977477163614968567274887328445976142661564504114588446937947654362455901320972603035784779000419 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1611232408893408011969472682556759900482924749864369323413168366333255838650157834414192520211450312434778074949001933239713905980788109044468823151730756282979 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanH0) + ((q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G009082P00AtanUp - q11EdgeS002G009082P00AtanDown)) = N3.frac (1611232408893408011969472682556759900482924749864369323413168366333255838650157834414192520211450312434778074949001933239713905980788109044468823151730756282979) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G009082P00AtanSeries.lo = N3.frac (1611232408873313800153876927453600216290463995095451717506601027911240700813717559553703961942666429899112758980049843036089972794011119834829220051941238117789) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db23a3c08ecd1231
  have hBridge52 : q11EdgeS002G009082P00AtanSeries.hi = N3.frac (1611232408893408011969472682556759900482924749864369323413168366333255838650157834414192520211450312434778074949001933239713905980788109044468823151730756282979) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbac8818e142a1f4
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1611232408873313800153876927453600216290463995095451717506601027911240700813717559553703961942666429899112758980049843036089972794011119834829220051941238117789 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1611232408873313800153876927453600216290463995095451717506601027911240700813717559553703961942666429899112758980049843036089972794011119834829220051941238117789 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanH0) - ((q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanP6) / (13 : Rat))) = q11EdgeS002G009082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1611232408893408011969472682556759900482924749864369323413168366333255838650157834414192520211450312434778074949001933239713905980788109044468823151730756282979 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1611232408893408011969472682556759900482924749864369323413168366333255838650157834414192520211450312434778074949001933239713905980788109044468823151730756282979 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanH0) + ((q11EdgeS002G009082P00AtanDown * q11EdgeS002G009082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G009082P00AtanUp - q11EdgeS002G009082P00AtanDown)) = q11EdgeS002G009082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0e399ea8c71875a8 : q11EdgeS002G009082P00AtanShifted.lo = N3.frac (1611232408873313800153876927453600216290463995095451717506601027911240700813717559553703961942666429899112758980049843036089972794011119834829220051941238117789) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6c4c85afdffc7a74 : q11EdgeS002G009082P00AtanShifted.hi = N3.frac (1611232408893408011969472682556759900482924749864369323413168366333255838650157834414192520211450312434778074949001933239713905980788109044468823151730756282979) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P00AtanShifted_exact : atanS q11EdgeS002G009082P00AtanReduced = q11EdgeS002G009082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G009082P00AtanReduced q11EdgeS002G009082P00AtanRatio q11EdgeS002G009082P00AtanIndex q11EdgeS002G009082P00AtanSeries q11EdgeS002G009082P00AtanShifted
    q11EdgeS002G009082P00AtanIndex_exact q11EdgeS002G009082P00AtanRatio_exact q11EdgeS002G009082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P00AtanSeries.lo = N3.frac (1611232408873313800153876927453600216290463995095451717506601027911240700813717559553703961942666429899112758980049843036089972794011119834829220051941238117789) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db23a3c08ecd1231
  have hBridge5 : q11EdgeS002G009082P00AtanSeries.hi = N3.frac (1611232408893408011969472682556759900482924749864369323413168366333255838650157834414192520211450312434778074949001933239713905980788109044468823151730756282979) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbac8818e142a1f4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1611232408873313800153876927453600216290463995095451717506601027911240700813717559553703961942666429899112758980049843036089972794011119834829220051941238117789 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1611232408873313800153876927453600216290463995095451717506601027911240700813717559553703961942666429899112758980049843036089972794011119834829220051941238117789 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G009082P00AtanSeries.lo) = N3.frac (1611232408873313800153876927453600216290463995095451717506601027911240700813717559553703961942666429899112758980049843036089972794011119834829220051941238117789) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1611232408893408011969472682556759900482924749864369323413168366333255838650157834414192520211450312434778074949001933239713905980788109044468823151730756282979 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1611232408893408011969472682556759900482924749864369323413168366333255838650157834414192520211450312434778074949001933239713905980788109044468823151730756282979 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G009082P00AtanSeries.hi) = N3.frac (1611232408893408011969472682556759900482924749864369323413168366333255838650157834414192520211450312434778074949001933239713905980788109044468823151730756282979) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G009082P00AtanShifted.lo = N3.frac (1611232408873313800153876927453600216290463995095451717506601027911240700813717559553703961942666429899112758980049843036089972794011119834829220051941238117789) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e399ea8c71875a8
  have hBridge17 : q11EdgeS002G009082P00AtanShifted.hi = N3.frac (1611232408893408011969472682556759900482924749864369323413168366333255838650157834414192520211450312434778074949001933239713905980788109044468823151730756282979) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c4c85afdffc7a74
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1611232408873313800153876927453600216290463995095451717506601027911240700813717559553703961942666429899112758980049843036089972794011119834829220051941238117789 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1611232408873313800153876927453600216290463995095451717506601027911240700813717559553703961942666429899112758980049843036089972794011119834829220051941238117789 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G009082P00AtanSeries.lo) = q11EdgeS002G009082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1611232408893408011969472682556759900482924749864369323413168366333255838650157834414192520211450312434778074949001933239713905980788109044468823151730756282979 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1611232408893408011969472682556759900482924749864369323413168366333255838650157834414192520211450312434778074949001933239713905980788109044468823151730756282979 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G009082P00AtanSeries.hi) = q11EdgeS002G009082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G009082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_69c3ae6dbc29c1a3 : q11EdgeS002G009082P00AtanPositive.lo = N3.frac (631021694347839584908204887230542213495395922453646667915739914609085821914979859379244854138710617631316838592344650624316100410552770487716431443351653351705102735057687401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f712f5b4f62ffbe : q11EdgeS002G009082P00AtanPositive.hi = N3.frac (631021694348222851584650527555335282724183002910840796320154842641256509850047488349584361894594667509898591258590935878924658828755884759134274367121317346923852442854419607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P00AtanPositive_exact : atanP q11EdgeS002G009082P00AtanMagnitude = q11EdgeS002G009082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G009082P00AtanMagnitude q11EdgeS002G009082P00AtanReduced q11EdgeS002G009082P00AtanShifted q11EdgeS002G009082P00AtanPositive
    q11EdgeS002G009082P00AtanReduced_exact q11EdgeS002G009082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P00AtanMagnitude = N3.frac (673283821200389256111) (49201843662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt7 : (1 : Int) * 49201843662500000000 < (673283821200389256111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 624081977537889256110 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G009082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G009082P00AtanShifted.lo = N3.frac (1611232408873313800153876927453600216290463995095451717506601027911240700813717559553703961942666429899112758980049843036089972794011119834829220051941238117789) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e399ea8c71875a8
  have hBridge24 : q11EdgeS002G009082P00AtanShifted.hi = N3.frac (1611232408893408011969472682556759900482924749864369323413168366333255838650157834414192520211450312434778074949001933239713905980788109044468823151730756282979) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c4c85afdffc7a74
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1611232408893408011969472682556759900482924749864369323413168366333255838650157834414192520211450312434778074949001933239713905980788109044468823151730756282979 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (631021694347839584908204887230542213495395922453646667915739914609085821914979859379244854138710617631316838592344650624316100410552770487716431443351653351705102735057687401 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082P00AtanShifted.hi) = N3.frac (631021694347839584908204887230542213495395922453646667915739914609085821914979859379244854138710617631316838592344650624316100410552770487716431443351653351705102735057687401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1611232408873313800153876927453600216290463995095451717506601027911240700813717559553703961942666429899112758980049843036089972794011119834829220051941238117789 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (631021694348222851584650527555335282724183002910840796320154842641256509850047488349584361894594667509898591258590935878924658828755884759134274367121317346923852442854419607 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082P00AtanShifted.lo) = N3.frac (631021694348222851584650527555335282724183002910840796320154842641256509850047488349584361894594667509898591258590935878924658828755884759134274367121317346923852442854419607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G009082P00AtanPositive.lo = N3.frac (631021694347839584908204887230542213495395922453646667915739914609085821914979859379244854138710617631316838592344650624316100410552770487716431443351653351705102735057687401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69c3ae6dbc29c1a3
  have hBridge46 : q11EdgeS002G009082P00AtanPositive.hi = N3.frac (631021694348222851584650527555335282724183002910840796320154842641256509850047488349584361894594667509898591258590935878924658828755884759134274367121317346923852442854419607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f712f5b4f62ffbe
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (631021694347839584908204887230542213495395922453646667915739914609085821914979859379244854138710617631316838592344650624316100410552770487716431443351653351705102735057687401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (631021694347839584908204887230542213495395922453646667915739914609085821914979859379244854138710617631316838592344650624316100410552770487716431443351653351705102735057687401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082P00AtanShifted.hi) = q11EdgeS002G009082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (631021694348222851584650527555335282724183002910840796320154842641256509850047488349584361894594667509898591258590935878924658828755884759134274367121317346923852442854419607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (631021694348222851584650527555335282724183002910840796320154842641256509850047488349584361894594667509898591258590935878924658828755884759134274367121317346923852442854419607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082P00AtanShifted.lo) = q11EdgeS002G009082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G009082P00AtanValue_exact : atanI q11EdgeS002G009082P00AtanArgument = q11EdgeS002G009082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G009082P00AtanArgument q11EdgeS002G009082P00AtanMagnitude q11EdgeS002G009082P00AtanPositive q11EdgeS002G009082P00AtanValue
    q11EdgeS002G009082P00AtanMagnitude_exact q11EdgeS002G009082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P00AtanArgument = N3.frac (673283821200389256111) (49201843662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt7 : (0 : Int) * 49201843662500000000 ≤ (673283821200389256111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673283821200389256111 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G009082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082P00AtanPositive.lo = N3.frac (631021694347839584908204887230542213495395922453646667915739914609085821914979859379244854138710617631316838592344650624316100410552770487716431443351653351705102735057687401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69c3ae6dbc29c1a3
  have hBridge10 : q11EdgeS002G009082P00AtanPositive.hi = N3.frac (631021694348222851584650527555335282724183002910840796320154842641256509850047488349584361894594667509898591258590935878924658828755884759134274367121317346923852442854419607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f712f5b4f62ffbe
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1646901928444 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (631021694347839584908204887230542213495395922453646667915739914609085821914979859379244854138710617631316838592344650624316100410552770487716431443351653351705102735057687401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 163309379580810565893822059562608069580964795478626624653180330590528709106879558421782984693005201027664814612051705837609118864548380224603535111335240548587535535676850176 rfl
  have hInt13 : (631021694347839584908204887230542213495395922453646667915739914609085821914979859379244854138710617631316838592344650624316100410552770487716431443351653351705102735057687401 : Int) * 1099511627776 < ((1646901928444 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 257975991655422892776875454419103941309317035847115813753319268483443710490402056791693876189338663997654301635165275301277142052907069861359846389417450651412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS002G009082P00AtanPositive.lo) = N3.frac (1646901928444) 1099511627776 := root129_rdn_cert (1646901928444 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1646901928446 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (631021694348222851584650527555335282724183002910840796320154842641256509850047488349584361894594667509898591258590935878924658828755884759134274367121317346923852442854419607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 163430175635620618714977423687635850298877375720699331812566317676489211332404939242954647725259368357826850372717396798016779506261674703306495082129521763696921888300204031 rfl
  have hInt17 : (631021694348222851584650527555335282724183002910840796320154842641256509850047488349584361894594667509898591258590935878924658828755884759134274367121317346923852442854419607 : Int) * 1099511627776 ≤ (1646901928446 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 257855195600612839955720090294076160591404455605043106593933281397483208264876675970522213157084496667492265874499584340869481411193775382656886418623169436303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS002G009082P00AtanPositive.hi) = N3.frac (1646901928446) 1099511627776 := root129_rup_cert (1646901928446 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G009082P00AtanValue.lo = N3.frac (411725482111) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G009082P00AtanValue.hi = N3.frac (823450964223) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1646901928444 : Int) * 274877906944 = (411725482111 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G009082P00AtanPositive.lo) = q11EdgeS002G009082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1646901928446 : Int) * 549755813888 = (823450964223 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G009082P00AtanPositive.hi) = q11EdgeS002G009082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G009082P00 : EV := ⟨⟨((-294794403789 : Rat) / 1099511627776), ((-294794403785 : Rat) / 1099511627776)⟩, ⟨((210421681465 : Rat) / 274877906944), ((841686725861 : Rat) / 1099511627776)⟩, ⟨((411725482111 : Rat) / 274877906944), ((823450964223 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G009082P00AtU_exact : edge q11EdgeS002G009082P00U q11EdgeS002G009082Y = q11EdgeS002G009082P00 := by
  refine q11Edge082_exact q11EdgeS002G009082P00U q11EdgeS002G009082Y q11EdgeS002G009082P00LogArgument q11EdgeS002G009082P00AtanArgument q11EdgeS002G009082P00LogValue q11EdgeS002G009082P00AtanValue q11EdgeS002G009082P00
    q11EdgeS002G009082P00LogArgument_exact q11EdgeS002G009082P00AtanArgument_exact q11EdgeS002G009082P00LogValue_exact q11EdgeS002G009082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P00U = N3.frac (673283821200389256111) (313977208394829445000) := rfl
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
  have hInt18 : (0 : Int) * 313977208394829445000 ≤ (673283821200389256111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673283821200389256111 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G009082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62795441678965889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62795441678965888 rfl
  have hInt22 : (0 : Int) * 62795441678965889 ≤ (9840368732500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9840368732500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G009082P00LogValue.lo = N3.frac (210421681465) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G009082P00LogValue.hi = N3.frac (841686725861) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (210421681465 : Int) * (274877906944 : Int) = (210421681465 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P00LogValue.lo) = N3.frac (210421681465) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (841686725861 : Int) * (1099511627776 : Int) = (841686725861 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P00LogValue.hi) = N3.frac (841686725861) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G009082P00AtanValue.lo = N3.frac (411725482111) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G009082P00AtanValue.hi = N3.frac (823450964223) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((210421681465 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-64456225479 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P00LogValue.lo) - (1 : Rat)) = N3.frac (-64456225479) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86305397871690823793461166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (673283821200389256111 : Int) * (-64456225479 : Int) * (86305397871690823793461166080000 : Int) = (-43397333790655010334459694652169 : Int) * 313977208394829445000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P00LogValue.lo) - (1 : Rat))) = N3.frac (-43397333790655010334459694652169) (86305397871690823793461166080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539408736698067648709132288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9840368732500000 : Int) * (411725482111 : Int) * (539408736698067648709132288 : Int) = (126610330016830390447109375 : Int) * 62795441678965889 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G009082Y * q11EdgeS002G009082P00AtanValue.lo) = N3.frac (126610330016830390447109375) (539408736698067648709132288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86305397871690823793461166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539408736698067648709132288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86305397871690823793461166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-43397333790655010334459694652169 : Int) * 539408736698067648709132288 + (126610330016830390447109375 : Int) * 86305397871690823793461166080000) * (86305397871690823793461166080000 : Int) = (-23139680987962147862922194652169 : Int) * 86305397871690823793461166080000 * 539408736698067648709132288 := rfl
  have hBridge57 : ((q11EdgeS002G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P00AtanValue.lo)) = N3.frac (-23139680987962147862922194652169) (86305397871690823793461166080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((841686725861 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-257824901915 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P00LogValue.hi) - (1 : Rat)) = N3.frac (-257824901915) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (69044318297352659034768932864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (673283821200389256111 : Int) * (-257824901915 : Int) * (69044318297352659034768932864000 : Int) = (-34717867032389351503327677870513 : Int) * 313977208394829445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P00LogValue.hi) - (1 : Rat))) = N3.frac (-34717867032389351503327677870513) (69044318297352659034768932864000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1078817473396135297418264576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9840368732500000 : Int) * (823450964223 : Int) * (1078817473396135297418264576 : Int) = (253220660033968292417109375 : Int) * 62795441678965889 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G009082Y * q11EdgeS002G009082P00AtanValue.hi) = N3.frac (253220660033968292417109375) (1078817473396135297418264576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (69044318297352659034768932864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1078817473396135297418264576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (69044318297352659034768932864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-34717867032389351503327677870513 : Int) * 1078817473396135297418264576 + (253220660033968292417109375 : Int) * 69044318297352659034768932864000) * (69044318297352659034768932864000 : Int) = (-18511744790215380788632677870513 : Int) * 69044318297352659034768932864000 * 1078817473396135297418264576 := rfl
  have hBridge77 : ((q11EdgeS002G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P00AtanValue.hi)) = N3.frac (-18511744790215380788632677870513) (69044318297352659034768932864000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86305397871690823793461166080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-294794403789 : Int) * 86305397871690823793461166080000 ≤ (-23139680987962147862922194652169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65904863700857773233650958073856 rfl
  have hInt80 : (-23139680987962147862922194652169 : Int) * 1099511627776 < ((-294794403789 : Int)+1) * 86305397871690823793461166080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20400534170833050559810208006143 rfl
  have hBridge81 : (rdn ((q11EdgeS002G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P00AtanValue.lo))) = N3.frac (-294794403789) 1099511627776 := root129_rdn_cert (-294794403789 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (69044318297352659034768932864000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-294794403785 : Int)-1) * 69044318297352659034768932864000 < (-18511744790215380788632677870513 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15286813795259565164739440934911 rfl
  have hInt84 : (-18511744790215380788632677870513 : Int) * 1099511627776 ≤ (-294794403785 : Int) * 69044318297352659034768932864000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53757504502093093870029491929088 rfl
  have hBridge85 : (rup ((q11EdgeS002G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P00AtanValue.hi))) = N3.frac (-294794403785) 1099511627776 := root129_rup_cert (-294794403785 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G009082P00.g.lo = N3.frac (-294794403789) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-294794403789 : Int) * 1099511627776 = (-294794403789 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P00AtanValue.lo))) = q11EdgeS002G009082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G009082P00.g.hi = N3.frac (-294794403785) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-294794403785 : Int) * 1099511627776 = (-294794403785 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P00AtanValue.hi))) = q11EdgeS002G009082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G009082P00.l.lo = N3.frac (210421681465) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (210421681465 : Int) * 274877906944 = (210421681465 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P00LogValue.lo) = q11EdgeS002G009082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G009082P00.l.hi = N3.frac (841686725861) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (841686725861 : Int) * 1099511627776 = (841686725861 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P00LogValue.hi) = q11EdgeS002G009082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G009082P00.a.lo = N3.frac (411725482111) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (411725482111 : Int) * 274877906944 = (411725482111 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G009082P00AtanValue.lo = q11EdgeS002G009082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G009082P00.a.hi = N3.frac (823450964223) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (823450964223 : Int) * 549755813888 = (823450964223 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G009082P00AtanValue.hi = q11EdgeS002G009082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G009082P00_exact : edge (q11EdgeS002G009082X - pinnedEdge 0) q11EdgeS002G009082Y = q11EdgeS002G009082P00 := by
  rw [q11EdgeS002G009082P00U_exact]
  exact q11EdgeS002G009082P00AtU_exact

end Li2Lean.P0.Q11Data
end
