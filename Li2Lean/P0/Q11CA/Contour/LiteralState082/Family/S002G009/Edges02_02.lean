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
def q11EdgeS002G009082P02U : Rat := ((594789519101681894861 : Rat) / 313977208394829445000)
def q11EdgeS002G009082P02LogArgument : Rat := ((356195393452999103095010981460523458209321 : Rat) / 98581687391410157710469410639008025000000)
def q11EdgeS002G009082P02AtanArgument : Rat := ((594789519101681894861 : Rat) / 49201843662500000000)
theorem q11EdgeS002G009082P02U_exact : q11EdgeS002G009082X - pinnedEdge 2 = q11EdgeS002G009082P02U := by
  have hBridge1 : q11EdgeS002G009082X = N3.frac (751778123299096617361) (313977208394829445000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751778123299096617361 : Int) * 32 - (16 : Int) * 313977208394829445000) * (313977208394829445000 : Int) = (594789519101681894861 : Int) * 313977208394829445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G009082X - pinnedEdge 2) = N3.frac (594789519101681894861) (313977208394829445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G009082P02U = N3.frac (594789519101681894861) (313977208394829445000) := rfl
  have hInt9 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (594789519101681894861 : Int) * 313977208394829445000 = (594789519101681894861 : Int) * 313977208394829445000 := rfl
  have hBridge12 : (q11EdgeS002G009082X - pinnedEdge 2) = q11EdgeS002G009082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G009082P02LogArgument_exact : q11EdgeS002G009082P02U ^ 2 + q11EdgeS002G009082Y ^ 2 = q11EdgeS002G009082P02LogArgument := by
  have hBridge1 : q11EdgeS002G009082P02U = N3.frac (594789519101681894861) (313977208394829445000) := rfl
  have hInt2 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594789519101681894861 : Int) * (594789519101681894861 : Int) * (98581687391410157710469410639008025000000 : Int) = (353774572033210011681104731460523458209321 : Int) * 313977208394829445000 * 313977208394829445000 := rfl
  have hBridge6 : (q11EdgeS002G009082P02U * q11EdgeS002G009082P02U) = N3.frac (353774572033210011681104731460523458209321) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P02U ^ 2) = (q11EdgeS002G009082P02U * q11EdgeS002G009082P02U) := pow_two q11EdgeS002G009082P02U
  have hBridge8 : (q11EdgeS002G009082P02U ^ 2) = N3.frac (353774572033210011681104731460523458209321) (98581687391410157710469410639008025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((353774572033210011681104731460523458209321 : Int) * 3943267495656406308418776425560321 + (96832856791563656556250000000000 : Int) * 98581687391410157710469410639008025000000) * (98581687391410157710469410639008025000000 : Int) = (356195393452999103095010981460523458209321 : Int) * 98581687391410157710469410639008025000000 * 3943267495656406308418776425560321 := rfl
  have hBridge21 : ((q11EdgeS002G009082P02U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = N3.frac (356195393452999103095010981460523458209321) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G009082P02LogArgument = N3.frac (356195393452999103095010981460523458209321) (98581687391410157710469410639008025000000) := rfl
  have hInt23 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (356195393452999103095010981460523458209321 : Int) * 98581687391410157710469410639008025000000 = (356195393452999103095010981460523458209321 : Int) * 98581687391410157710469410639008025000000 := rfl
  have hBridge26 : ((q11EdgeS002G009082P02U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = q11EdgeS002G009082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G009082P02AtanArgument_exact : q11EdgeS002G009082P02U / q11EdgeS002G009082Y = q11EdgeS002G009082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G009082P02U = N3.frac (594789519101681894861) (313977208394829445000) := rfl
  have hBridge2 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9840368732500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (594789519101681894861 : Int) * 62795441678965889 * (49201843662500000000 : Int) = (594789519101681894861 : Int) * 313977208394829445000 * (9840368732500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G009082P02U / q11EdgeS002G009082Y) = N3.frac (594789519101681894861) (49201843662500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G009082P02AtanArgument = N3.frac (594789519101681894861) (49201843662500000000) := rfl
  have hInt10 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (594789519101681894861 : Int) * 49201843662500000000 = (594789519101681894861 : Int) * 49201843662500000000 := rfl
  have hBridge13 : (q11EdgeS002G009082P02U / q11EdgeS002G009082Y) = q11EdgeS002G009082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G009082P02LogK : Int := 2
def q11EdgeS002G009082P02LogDown : Rat := ((993188966493 : Rat) / 1099511627776)
def q11EdgeS002G009082P02LogUp : Rat := ((496594483247 : Rat) / 549755813888)
def q11EdgeS002G009082P02LogY : Rat := ((-106322661283 : Rat) / 2092700594269)
theorem q11EdgeS002G009082P02LogK_exact : logRed q11EdgeS002G009082P02LogArgument = q11EdgeS002G009082P02LogK := by
  have hBridge1 : q11EdgeS002G009082P02LogArgument = N3.frac (356195393452999103095010981460523458209321) (98581687391410157710469410639008025000000) := rfl
  have hInt2 : (98581687391410157710469410639008025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (27225249441452700439173563648522338645081 : Int) * 356195393452999103095010981460523458209321 + (-98370282486149389190626883002363177144705 : Int) * 98581687391410157710469410639008025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G009082P02LogArgument.num = (356195393452999103095010981460523458209321 : Int) ∧ q11EdgeS002G009082P02LogArgument.den = (98581687391410157710469410639008025000000 : Nat) := N3.canonical hInt2 (27225249441452700439173563648522338645081) (-98370282486149389190626883002363177144705) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 356195393452999103095010981460523458209321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (356195393452999103095010981460523458209321 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 356195393452999103095010981460523458209321 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (356195393452999103095010981460523458209321 : Int) * 1 * (394326749565640630841877642556032100000000 : Int) = (356195393452999103095010981460523458209321 : Int) * 98581687391410157710469410639008025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G009082P02LogArgument / pow2z (2 : Int)) = N3.frac (356195393452999103095010981460523458209321) (394326749565640630841877642556032100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (356195393452999103095010981460523458209321 : Int) * 3 ≤ (4 : Int) * 394326749565640630841877642556032100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 508720817903565214082477625842558025372037 rfl
  have hBridge42 : (q11EdgeS002G009082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (394326749565640630841877642556032100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394326749565640630841877642556032099999999 rfl
  have hInt45 : (2 : Int) * 394326749565640630841877642556032100000000 ≤ (356195393452999103095010981460523458209321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 279932681227716047601277659269506174627963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G009082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G009082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G009082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 356195393452999103095010981460523458209321 : Int) - (Nat.log2 98581687391410157710469410639008025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G009082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G009082P02LogDown_exact : rdn (q11EdgeS002G009082P02LogArgument / pow2z q11EdgeS002G009082P02LogK) = q11EdgeS002G009082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G009082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G009082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P02LogArgument = N3.frac (356195393452999103095010981460523458209321) (98581687391410157710469410639008025000000) := rfl
  have hInt10 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (394326749565640630841877642556032100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (356195393452999103095010981460523458209321 : Int) * 1 * (394326749565640630841877642556032100000000 : Int) = (356195393452999103095010981460523458209321 : Int) * 98581687391410157710469410639008025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P02LogArgument / pow2z q11EdgeS002G009082P02LogK) = N3.frac (356195393452999103095010981460523458209321) (394326749565640630841877642556032100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (394326749565640630841877642556032100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (993188966493 : Int) * 394326749565640630841877642556032100000000 ≤ (356195393452999103095010981460523458209321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177162383770567496466709178830817545700096 rfl
  have hInt18 : (356195393452999103095010981460523458209321 : Int) * 1099511627776 < ((993188966493 : Int)+1) * 394326749565640630841877642556032100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217164365795073134375168463725214554299903 rfl
  have hBridge19 : (rdn (q11EdgeS002G009082P02LogArgument / pow2z q11EdgeS002G009082P02LogK)) = N3.frac (993188966493) 1099511627776 := root129_rdn_cert (993188966493 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082P02LogDown = N3.frac (993188966493) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (993188966493 : Int) * 1099511627776 = (993188966493 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G009082P02LogArgument / pow2z q11EdgeS002G009082P02LogK)) = q11EdgeS002G009082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082P02LogUp_exact : rup (q11EdgeS002G009082P02LogArgument / pow2z q11EdgeS002G009082P02LogK) = q11EdgeS002G009082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G009082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G009082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P02LogArgument = N3.frac (356195393452999103095010981460523458209321) (98581687391410157710469410639008025000000) := rfl
  have hInt10 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (394326749565640630841877642556032100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (356195393452999103095010981460523458209321 : Int) * 1 * (394326749565640630841877642556032100000000 : Int) = (356195393452999103095010981460523458209321 : Int) * 98581687391410157710469410639008025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P02LogArgument / pow2z q11EdgeS002G009082P02LogK) = N3.frac (356195393452999103095010981460523458209321) (394326749565640630841877642556032100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (394326749565640630841877642556032100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((993188966494 : Int)-1) * 394326749565640630841877642556032100000000 < (356195393452999103095010981460523458209321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177162383770567496466709178830817545700095 rfl
  have hInt18 : (356195393452999103095010981460523458209321 : Int) * 1099511627776 ≤ (993188966494 : Int) * 394326749565640630841877642556032100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217164365795073134375168463725214554299904 rfl
  have hBridge19 : (rup (q11EdgeS002G009082P02LogArgument / pow2z q11EdgeS002G009082P02LogK)) = N3.frac (993188966494) 1099511627776 := root129_rup_cert (993188966494 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082P02LogUp = N3.frac (496594483247) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (993188966494 : Int) * 549755813888 = (496594483247 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G009082P02LogArgument / pow2z q11EdgeS002G009082P02LogK)) = q11EdgeS002G009082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082P02LogY_exact : logCoordinate q11EdgeS002G009082P02LogDown = q11EdgeS002G009082P02LogY := by
  have hBridge1 : q11EdgeS002G009082P02LogDown = N3.frac (993188966493) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((993188966493 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-106322661283 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G009082P02LogDown - (1 : Rat)) = N3.frac (-106322661283) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((993188966493 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2092700594269 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G009082P02LogDown + (1 : Rat)) = N3.frac (2092700594269) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-106322661283 : Int) * 1099511627776 * (2092700594269 : Int) = (-106322661283 : Int) * 1099511627776 * (2092700594269 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G009082P02LogDown - (1 : Rat)) / (q11EdgeS002G009082P02LogDown + (1 : Rat))) = N3.frac (-106322661283) (2092700594269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G009082P02LogDown = ((q11EdgeS002G009082P02LogDown - (1 : Rat)) / (q11EdgeS002G009082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G009082P02LogDown = N3.frac (-106322661283) (2092700594269) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G009082P02LogY = N3.frac (-106322661283) (2092700594269) := rfl
  have hInt23 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-106322661283 : Int) * 2092700594269 = (-106322661283 : Int) * 2092700594269 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G009082P02LogDown = q11EdgeS002G009082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G009082P02LogH0 : Rat := ((5586609487233231150616463734755681330259502325356246902045808377619721935608715190194577093294335662526732365732805384784798028 : Rat) / 5581799279990076852403228507198768727653319967600599687836869097800071241470044345454657469518516088160713096539904921707580465)
def q11EdgeS002G009082P02LogH1 : Rat := ((425512292487397493430944472538508597804287739264471975140132825180672584960663068426554522221050966467 : Rat) / 1274559223210978790341517935802653244744387745734089709523512497969322312771359533115134229365050977065)
def q11EdgeS002G009082P02LogH2 : Rat := ((58314618036398755482248261266512779548327320078931308380853433766037683648608 : Rat) / 291035404890994511450340355183191369435892222506325001656988996489586454957665)
def q11EdgeS002G009082P02LogH3 : Rat := ((1902551713425309348394307081062558931749786879304735 : Rat) / 13291121410063247945356417656847509428014865591136453)
def q11EdgeS002G009082P02LogH4 : Rat := ((48275094124512779236942772 : Rat) / 433560181948128749808791739)
def q11EdgeS002G009082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082P02LogP1 : Rat := ((11304508302299547206089 : Rat) / 4379395777253825755644361)
def q11EdgeS002G009082P02LogP2 : Rat := ((127791907956759390960237739430431725838675921 : Rat) / 19179107373828640613789924468755424860050311098321)
def q11EdgeS002G009082P02LogP3 : Rat := ((1444624684463886101115701201469580653925102875290037944474668882969 : Rat) / 83992901844442860447428673934542963762162257577582973061180085566980217881)
def q11EdgeS002G009082P02LogP4 : Rat := ((16330771739228864137323215980972976743385267725726014778963940878026310487364750465198241 : Rat) / 367838159656848135740697816970462696895927199346057636226121933035879455345269706526734265329019041)
def q11EdgeS002G009082P02LogP5 : Rat := ((184611344709071510766163568645928228207508453157253023905137055490428567658934246575114828398409578119067289449 : Rat) / 1610908883114019293622865370042934697735445878095411165320885742510843071131325929424143569846613589656771456432872993277801)
def q11EdgeS002G009082P02LogP6 : Rat := ((2086940478962382480687714106031153135052995449096922077925331578516214957785172930003964501254062303364411981769521299931038218254961 : Rat) / 7054807560250212868519129189326193597822008576517732245521651213179936397181120983877151251972376356348058299154087455774501594022767238386232130161)
theorem q11EdgeS002G009082P02LogH6_exact : hsum (q11EdgeS002G009082P02LogY ^ 2) 6 0 = q11EdgeS002G009082P02LogH6 := by
  have hBridge1 : q11EdgeS002G009082P02LogY = N3.frac (-106322661283) (2092700594269) := rfl
  have hInt2 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106322661283 : Int) * (-106322661283 : Int) * (4379395777253825755644361 : Int) = (11304508302299547206089 : Int) * 2092700594269 * 2092700594269 := rfl
  have hBridge6 : (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) = N3.frac (11304508302299547206089) (4379395777253825755644361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P02LogY ^ 2) = (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) := pow_two q11EdgeS002G009082P02LogY
  have hBridge8 : (q11EdgeS002G009082P02LogY ^ 2) = N3.frac (11304508302299547206089) (4379395777253825755644361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G009082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G009082P02LogH5_exact : hsum (q11EdgeS002G009082P02LogY ^ 2) 5 1 = q11EdgeS002G009082P02LogH5 := by
  have hBridge1 : q11EdgeS002G009082P02LogY = N3.frac (-106322661283) (2092700594269) := rfl
  have hInt2 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106322661283 : Int) * (-106322661283 : Int) * (4379395777253825755644361 : Int) = (11304508302299547206089 : Int) * 2092700594269 * 2092700594269 := rfl
  have hBridge6 : (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) = N3.frac (11304508302299547206089) (4379395777253825755644361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P02LogY ^ 2) = (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) := pow_two q11EdgeS002G009082P02LogY
  have hBridge8 : (q11EdgeS002G009082P02LogY ^ 2) = N3.frac (11304508302299547206089) (4379395777253825755644361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11304508302299547206089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4379395777253825755644361 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G009082P02LogY ^ 2) * q11EdgeS002G009082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082P02LogY ^ 2) * q11EdgeS002G009082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082P02LogY ^ 2) * q11EdgeS002G009082P02LogH6)) = q11EdgeS002G009082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P02LogY ^ 2) 5 0 q11EdgeS002G009082P02LogH6 q11EdgeS002G009082P02LogH5 q11EdgeS002G009082P02LogH6_exact hBridge32
theorem q11EdgeS002G009082P02LogH4_exact : hsum (q11EdgeS002G009082P02LogY ^ 2) 4 2 = q11EdgeS002G009082P02LogH4 := by
  have hBridge1 : q11EdgeS002G009082P02LogY = N3.frac (-106322661283) (2092700594269) := rfl
  have hInt2 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106322661283 : Int) * (-106322661283 : Int) * (4379395777253825755644361 : Int) = (11304508302299547206089 : Int) * 2092700594269 * 2092700594269 := rfl
  have hBridge6 : (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) = N3.frac (11304508302299547206089) (4379395777253825755644361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P02LogY ^ 2) = (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) := pow_two q11EdgeS002G009082P02LogY
  have hBridge8 : (q11EdgeS002G009082P02LogY ^ 2) = N3.frac (11304508302299547206089) (4379395777253825755644361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P02LogH4 = N3.frac (48275094124512779236942772) (433560181948128749808791739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48173353549792083312087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11304508302299547206089 : Int) * (1 : Int) * (48173353549792083312087971 : Int) = (11304508302299547206089 : Int) * 4379395777253825755644361 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G009082P02LogY ^ 2) * q11EdgeS002G009082P02LogH5) = N3.frac (11304508302299547206089) (48173353549792083312087971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48173353549792083312087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (433560181948128749808791739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48173353549792083312087971 + (11304508302299547206089 : Int) * 9) * (433560181948128749808791739 : Int) = (48275094124512779236942772 : Int) * 9 * 48173353549792083312087971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082P02LogY ^ 2) * q11EdgeS002G009082P02LogH5)) = N3.frac (48275094124512779236942772) (433560181948128749808791739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (433560181948128749808791739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (433560181948128749808791739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48275094124512779236942772 : Int) * 433560181948128749808791739 = (48275094124512779236942772 : Int) * 433560181948128749808791739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082P02LogY ^ 2) * q11EdgeS002G009082P02LogH5)) = q11EdgeS002G009082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P02LogY ^ 2) 4 1 q11EdgeS002G009082P02LogH5 q11EdgeS002G009082P02LogH4 q11EdgeS002G009082P02LogH5_exact hBridge32
theorem q11EdgeS002G009082P02LogH3_exact : hsum (q11EdgeS002G009082P02LogY ^ 2) 3 3 = q11EdgeS002G009082P02LogH3 := by
  have hBridge1 : q11EdgeS002G009082P02LogY = N3.frac (-106322661283) (2092700594269) := rfl
  have hInt2 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106322661283 : Int) * (-106322661283 : Int) * (4379395777253825755644361 : Int) = (11304508302299547206089 : Int) * 2092700594269 * 2092700594269 := rfl
  have hBridge6 : (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) = N3.frac (11304508302299547206089) (4379395777253825755644361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P02LogY ^ 2) = (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) := pow_two q11EdgeS002G009082P02LogY
  have hBridge8 : (q11EdgeS002G009082P02LogY ^ 2) = N3.frac (11304508302299547206089) (4379395777253825755644361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P02LogH3 = N3.frac (1902551713425309348394307081062558931749786879304735) (13291121410063247945356417656847509428014865591136453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P02LogH4 = N3.frac (48275094124512779236942772) (433560181948128749808791739) := rfl
  have hInt19 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (433560181948128749808791739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1898731630009035420765202522406787061144980798733779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11304508302299547206089 : Int) * (48275094124512779236942772 : Int) * (1898731630009035420765202522406787061144980798733779 : Int) = (545726202324846804157794093681695800686582938708 : Int) * 4379395777253825755644361 * 433560181948128749808791739 := rfl
  have hBridge23 : ((q11EdgeS002G009082P02LogY ^ 2) * q11EdgeS002G009082P02LogH4) = N3.frac (545726202324846804157794093681695800686582938708) (1898731630009035420765202522406787061144980798733779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1898731630009035420765202522406787061144980798733779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13291121410063247945356417656847509428014865591136453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1898731630009035420765202522406787061144980798733779 + (545726202324846804157794093681695800686582938708 : Int) * 7) * (13291121410063247945356417656847509428014865591136453 : Int) = (1902551713425309348394307081062558931749786879304735 : Int) * 7 * 1898731630009035420765202522406787061144980798733779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082P02LogY ^ 2) * q11EdgeS002G009082P02LogH4)) = N3.frac (1902551713425309348394307081062558931749786879304735) (13291121410063247945356417656847509428014865591136453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13291121410063247945356417656847509428014865591136453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13291121410063247945356417656847509428014865591136453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1902551713425309348394307081062558931749786879304735 : Int) * 13291121410063247945356417656847509428014865591136453 = (1902551713425309348394307081062558931749786879304735 : Int) * 13291121410063247945356417656847509428014865591136453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082P02LogY ^ 2) * q11EdgeS002G009082P02LogH4)) = q11EdgeS002G009082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P02LogY ^ 2) 3 2 q11EdgeS002G009082P02LogH4 q11EdgeS002G009082P02LogH3 q11EdgeS002G009082P02LogH4_exact hBridge32
theorem q11EdgeS002G009082P02LogH2_exact : hsum (q11EdgeS002G009082P02LogY ^ 2) 2 4 = q11EdgeS002G009082P02LogH2 := by
  have hBridge1 : q11EdgeS002G009082P02LogY = N3.frac (-106322661283) (2092700594269) := rfl
  have hInt2 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106322661283 : Int) * (-106322661283 : Int) * (4379395777253825755644361 : Int) = (11304508302299547206089 : Int) * 2092700594269 * 2092700594269 := rfl
  have hBridge6 : (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) = N3.frac (11304508302299547206089) (4379395777253825755644361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P02LogY ^ 2) = (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) := pow_two q11EdgeS002G009082P02LogY
  have hBridge8 : (q11EdgeS002G009082P02LogY ^ 2) = N3.frac (11304508302299547206089) (4379395777253825755644361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P02LogH2 = N3.frac (58314618036398755482248261266512779548327320078931308380853433766037683648608) (291035404890994511450340355183191369435892222506325001656988996489586454957665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P02LogH3 = N3.frac (1902551713425309348394307081062558931749786879304735) (13291121410063247945356417656847509428014865591136453) := rfl
  have hInt19 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13291121410063247945356417656847509428014865591136453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58207080978198902290068071036638273887178444501265000331397799297917290991533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11304508302299547206089 : Int) * (1902551713425309348394307081062558931749786879304735 : Int) * (58207080978198902290068071036638273887178444501265000331397799297917290991533 : Int) = (21507411639970638436038045974901132229775115533261609891126893624078531415 : Int) * 4379395777253825755644361 * 13291121410063247945356417656847509428014865591136453 := rfl
  have hBridge23 : ((q11EdgeS002G009082P02LogY ^ 2) * q11EdgeS002G009082P02LogH3) = N3.frac (21507411639970638436038045974901132229775115533261609891126893624078531415) (58207080978198902290068071036638273887178444501265000331397799297917290991533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58207080978198902290068071036638273887178444501265000331397799297917290991533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (291035404890994511450340355183191369435892222506325001656988996489586454957665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58207080978198902290068071036638273887178444501265000331397799297917290991533 + (21507411639970638436038045974901132229775115533261609891126893624078531415 : Int) * 5) * (291035404890994511450340355183191369435892222506325001656988996489586454957665 : Int) = (58314618036398755482248261266512779548327320078931308380853433766037683648608 : Int) * 5 * 58207080978198902290068071036638273887178444501265000331397799297917290991533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082P02LogY ^ 2) * q11EdgeS002G009082P02LogH3)) = N3.frac (58314618036398755482248261266512779548327320078931308380853433766037683648608) (291035404890994511450340355183191369435892222506325001656988996489586454957665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (291035404890994511450340355183191369435892222506325001656988996489586454957665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (291035404890994511450340355183191369435892222506325001656988996489586454957665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58314618036398755482248261266512779548327320078931308380853433766037683648608 : Int) * 291035404890994511450340355183191369435892222506325001656988996489586454957665 = (58314618036398755482248261266512779548327320078931308380853433766037683648608 : Int) * 291035404890994511450340355183191369435892222506325001656988996489586454957665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082P02LogY ^ 2) * q11EdgeS002G009082P02LogH3)) = q11EdgeS002G009082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P02LogY ^ 2) 2 3 q11EdgeS002G009082P02LogH3 q11EdgeS002G009082P02LogH2 q11EdgeS002G009082P02LogH3_exact hBridge32
theorem q11EdgeS002G009082P02LogH1_exact : hsum (q11EdgeS002G009082P02LogY ^ 2) 1 5 = q11EdgeS002G009082P02LogH1 := by
  have hBridge1 : q11EdgeS002G009082P02LogY = N3.frac (-106322661283) (2092700594269) := rfl
  have hInt2 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106322661283 : Int) * (-106322661283 : Int) * (4379395777253825755644361 : Int) = (11304508302299547206089 : Int) * 2092700594269 * 2092700594269 := rfl
  have hBridge6 : (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) = N3.frac (11304508302299547206089) (4379395777253825755644361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P02LogY ^ 2) = (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) := pow_two q11EdgeS002G009082P02LogY
  have hBridge8 : (q11EdgeS002G009082P02LogY ^ 2) = N3.frac (11304508302299547206089) (4379395777253825755644361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P02LogH1 = N3.frac (425512292487397493430944472538508597804287739264471975140132825180672584960663068426554522221050966467) (1274559223210978790341517935802653244744387745734089709523512497969322312771359533115134229365050977065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P02LogH2 = N3.frac (58314618036398755482248261266512779548327320078931308380853433766037683648608) (291035404890994511450340355183191369435892222506325001656988996489586454957665) := rfl
  have hInt19 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (291035404890994511450340355183191369435892222506325001656988996489586454957665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1274559223210978790341517935802653244744387745734089709523512497969322312771359533115134229365050977065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11304508302299547206089 : Int) * (58314618036398755482248261266512779548327320078931308380853433766037683648608 : Int) * (1274559223210978790341517935802653244744387745734089709523512497969322312771359533115134229365050977065 : Int) = (659218083737896650438493937624182889491824019775405298961992524231814036876557388176445766033974112 : Int) * 4379395777253825755644361 * 291035404890994511450340355183191369435892222506325001656988996489586454957665 := rfl
  have hBridge23 : ((q11EdgeS002G009082P02LogY ^ 2) * q11EdgeS002G009082P02LogH2) = N3.frac (659218083737896650438493937624182889491824019775405298961992524231814036876557388176445766033974112) (1274559223210978790341517935802653244744387745734089709523512497969322312771359533115134229365050977065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1274559223210978790341517935802653244744387745734089709523512497969322312771359533115134229365050977065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1274559223210978790341517935802653244744387745734089709523512497969322312771359533115134229365050977065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1274559223210978790341517935802653244744387745734089709523512497969322312771359533115134229365050977065 + (659218083737896650438493937624182889491824019775405298961992524231814036876557388176445766033974112 : Int) * 3) * (1274559223210978790341517935802653244744387745734089709523512497969322312771359533115134229365050977065 : Int) = (425512292487397493430944472538508597804287739264471975140132825180672584960663068426554522221050966467 : Int) * 3 * 1274559223210978790341517935802653244744387745734089709523512497969322312771359533115134229365050977065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082P02LogY ^ 2) * q11EdgeS002G009082P02LogH2)) = N3.frac (425512292487397493430944472538508597804287739264471975140132825180672584960663068426554522221050966467) (1274559223210978790341517935802653244744387745734089709523512497969322312771359533115134229365050977065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1274559223210978790341517935802653244744387745734089709523512497969322312771359533115134229365050977065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1274559223210978790341517935802653244744387745734089709523512497969322312771359533115134229365050977065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (425512292487397493430944472538508597804287739264471975140132825180672584960663068426554522221050966467 : Int) * 1274559223210978790341517935802653244744387745734089709523512497969322312771359533115134229365050977065 = (425512292487397493430944472538508597804287739264471975140132825180672584960663068426554522221050966467 : Int) * 1274559223210978790341517935802653244744387745734089709523512497969322312771359533115134229365050977065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082P02LogY ^ 2) * q11EdgeS002G009082P02LogH2)) = q11EdgeS002G009082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P02LogY ^ 2) 1 4 q11EdgeS002G009082P02LogH2 q11EdgeS002G009082P02LogH1 q11EdgeS002G009082P02LogH2_exact hBridge32
theorem q11EdgeS002G009082P02LogH0_exact : hsum (q11EdgeS002G009082P02LogY ^ 2) 0 6 = q11EdgeS002G009082P02LogH0 := by
  have hBridge1 : q11EdgeS002G009082P02LogY = N3.frac (-106322661283) (2092700594269) := rfl
  have hInt2 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106322661283 : Int) * (-106322661283 : Int) * (4379395777253825755644361 : Int) = (11304508302299547206089 : Int) * 2092700594269 * 2092700594269 := rfl
  have hBridge6 : (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) = N3.frac (11304508302299547206089) (4379395777253825755644361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P02LogY ^ 2) = (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) := pow_two q11EdgeS002G009082P02LogY
  have hBridge8 : (q11EdgeS002G009082P02LogY ^ 2) = N3.frac (11304508302299547206089) (4379395777253825755644361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P02LogH0 = N3.frac (5586609487233231150616463734755681330259502325356246902045808377619721935608715190194577093294335662526732365732805384784798028) (5581799279990076852403228507198768727653319967600599687836869097800071241470044345454657469518516088160713096539904921707580465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P02LogH1 = N3.frac (425512292487397493430944472538508597804287739264471975140132825180672584960663068426554522221050966467) (1274559223210978790341517935802653244744387745734089709523512497969322312771359533115134229365050977065) := rfl
  have hInt19 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1274559223210978790341517935802653244744387745734089709523512497969322312771359533115134229365050977065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5581799279990076852403228507198768727653319967600599687836869097800071241470044345454657469518516088160713096539904921707580465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11304508302299547206089 : Int) * (425512292487397493430944472538508597804287739264471975140132825180672584960663068426554522221050966467 : Int) * (5581799279990076852403228507198768727653319967600599687836869097800071241470044345454657469518516088160713096539904921707580465 : Int) = (4810207243154298213235227556912602606182357755647214208939279819650694138670844739919623775819574366019269192900463077217563 : Int) * 4379395777253825755644361 * 1274559223210978790341517935802653244744387745734089709523512497969322312771359533115134229365050977065 := rfl
  have hBridge23 : ((q11EdgeS002G009082P02LogY ^ 2) * q11EdgeS002G009082P02LogH1) = N3.frac (4810207243154298213235227556912602606182357755647214208939279819650694138670844739919623775819574366019269192900463077217563) (5581799279990076852403228507198768727653319967600599687836869097800071241470044345454657469518516088160713096539904921707580465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5581799279990076852403228507198768727653319967600599687836869097800071241470044345454657469518516088160713096539904921707580465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5581799279990076852403228507198768727653319967600599687836869097800071241470044345454657469518516088160713096539904921707580465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5581799279990076852403228507198768727653319967600599687836869097800071241470044345454657469518516088160713096539904921707580465 + (4810207243154298213235227556912602606182357755647214208939279819650694138670844739919623775819574366019269192900463077217563 : Int) * 1) * (5581799279990076852403228507198768727653319967600599687836869097800071241470044345454657469518516088160713096539904921707580465 : Int) = (5586609487233231150616463734755681330259502325356246902045808377619721935608715190194577093294335662526732365732805384784798028 : Int) * 1 * 5581799279990076852403228507198768727653319967600599687836869097800071241470044345454657469518516088160713096539904921707580465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082P02LogY ^ 2) * q11EdgeS002G009082P02LogH1)) = N3.frac (5586609487233231150616463734755681330259502325356246902045808377619721935608715190194577093294335662526732365732805384784798028) (5581799279990076852403228507198768727653319967600599687836869097800071241470044345454657469518516088160713096539904921707580465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5581799279990076852403228507198768727653319967600599687836869097800071241470044345454657469518516088160713096539904921707580465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5581799279990076852403228507198768727653319967600599687836869097800071241470044345454657469518516088160713096539904921707580465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5586609487233231150616463734755681330259502325356246902045808377619721935608715190194577093294335662526732365732805384784798028 : Int) * 5581799279990076852403228507198768727653319967600599687836869097800071241470044345454657469518516088160713096539904921707580465 = (5586609487233231150616463734755681330259502325356246902045808377619721935608715190194577093294335662526732365732805384784798028 : Int) * 5581799279990076852403228507198768727653319967600599687836869097800071241470044345454657469518516088160713096539904921707580465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082P02LogY ^ 2) * q11EdgeS002G009082P02LogH1)) = q11EdgeS002G009082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P02LogY ^ 2) 0 5 q11EdgeS002G009082P02LogH1 q11EdgeS002G009082P02LogH0 q11EdgeS002G009082P02LogH1_exact hBridge32
theorem q11EdgeS002G009082P02LogP0_exact : (q11EdgeS002G009082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G009082P02LogP0 := by
  have hBridge1 : q11EdgeS002G009082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G009082P02LogP1_exact : (q11EdgeS002G009082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G009082P02LogP1 := by
  have hBridge1 : q11EdgeS002G009082P02LogP1 = N3.frac (11304508302299547206089) (4379395777253825755644361) := rfl
  have hBridge2 : q11EdgeS002G009082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082P02LogY = N3.frac (-106322661283) (2092700594269) := rfl
  have hInt4 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106322661283 : Int) * (-106322661283 : Int) * (4379395777253825755644361 : Int) = (11304508302299547206089 : Int) * 2092700594269 * 2092700594269 := rfl
  have hBridge8 : (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) = N3.frac (11304508302299547206089) (4379395777253825755644361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P02LogY ^ 2) = (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) := pow_two q11EdgeS002G009082P02LogY
  have hBridge10 : (q11EdgeS002G009082P02LogY ^ 2) = N3.frac (11304508302299547206089) (4379395777253825755644361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11304508302299547206089 : Int) * (4379395777253825755644361 : Int) = (11304508302299547206089 : Int) * 1 * 4379395777253825755644361 := rfl
  have hBridge15 : (q11EdgeS002G009082P02LogP0 * (q11EdgeS002G009082P02LogY ^ 2)) = N3.frac (11304508302299547206089) (4379395777253825755644361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11304508302299547206089 : Int) * 4379395777253825755644361 = (11304508302299547206089 : Int) * 4379395777253825755644361 := rfl
  have hBridge19 : (q11EdgeS002G009082P02LogP0 * (q11EdgeS002G009082P02LogY ^ 2)) = q11EdgeS002G009082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P02LogY ^ 2) 0 q11EdgeS002G009082P02LogP0 q11EdgeS002G009082P02LogP1 q11EdgeS002G009082P02LogP0_exact hBridge19
theorem q11EdgeS002G009082P02LogP2_exact : (q11EdgeS002G009082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G009082P02LogP2 := by
  have hBridge1 : q11EdgeS002G009082P02LogP2 = N3.frac (127791907956759390960237739430431725838675921) (19179107373828640613789924468755424860050311098321) := rfl
  have hBridge2 : q11EdgeS002G009082P02LogP1 = N3.frac (11304508302299547206089) (4379395777253825755644361) := rfl
  have hBridge3 : q11EdgeS002G009082P02LogY = N3.frac (-106322661283) (2092700594269) := rfl
  have hInt4 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106322661283 : Int) * (-106322661283 : Int) * (4379395777253825755644361 : Int) = (11304508302299547206089 : Int) * 2092700594269 * 2092700594269 := rfl
  have hBridge8 : (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) = N3.frac (11304508302299547206089) (4379395777253825755644361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P02LogY ^ 2) = (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) := pow_two q11EdgeS002G009082P02LogY
  have hBridge10 : (q11EdgeS002G009082P02LogY ^ 2) = N3.frac (11304508302299547206089) (4379395777253825755644361) := hBridge9.trans hBridge8
  have hInt11 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19179107373828640613789924468755424860050311098321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11304508302299547206089 : Int) * (11304508302299547206089 : Int) * (19179107373828640613789924468755424860050311098321 : Int) = (127791907956759390960237739430431725838675921 : Int) * 4379395777253825755644361 * 4379395777253825755644361 := rfl
  have hBridge15 : (q11EdgeS002G009082P02LogP1 * (q11EdgeS002G009082P02LogY ^ 2)) = N3.frac (127791907956759390960237739430431725838675921) (19179107373828640613789924468755424860050311098321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19179107373828640613789924468755424860050311098321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19179107373828640613789924468755424860050311098321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (127791907956759390960237739430431725838675921 : Int) * 19179107373828640613789924468755424860050311098321 = (127791907956759390960237739430431725838675921 : Int) * 19179107373828640613789924468755424860050311098321 := rfl
  have hBridge19 : (q11EdgeS002G009082P02LogP1 * (q11EdgeS002G009082P02LogY ^ 2)) = q11EdgeS002G009082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P02LogY ^ 2) 1 q11EdgeS002G009082P02LogP1 q11EdgeS002G009082P02LogP2 q11EdgeS002G009082P02LogP1_exact hBridge19
theorem q11EdgeS002G009082P02LogP3_exact : (q11EdgeS002G009082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G009082P02LogP3 := by
  have hBridge1 : q11EdgeS002G009082P02LogP3 = N3.frac (1444624684463886101115701201469580653925102875290037944474668882969) (83992901844442860447428673934542963762162257577582973061180085566980217881) := rfl
  have hBridge2 : q11EdgeS002G009082P02LogP2 = N3.frac (127791907956759390960237739430431725838675921) (19179107373828640613789924468755424860050311098321) := rfl
  have hBridge3 : q11EdgeS002G009082P02LogY = N3.frac (-106322661283) (2092700594269) := rfl
  have hInt4 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106322661283 : Int) * (-106322661283 : Int) * (4379395777253825755644361 : Int) = (11304508302299547206089 : Int) * 2092700594269 * 2092700594269 := rfl
  have hBridge8 : (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) = N3.frac (11304508302299547206089) (4379395777253825755644361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P02LogY ^ 2) = (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) := pow_two q11EdgeS002G009082P02LogY
  have hBridge10 : (q11EdgeS002G009082P02LogY ^ 2) = N3.frac (11304508302299547206089) (4379395777253825755644361) := hBridge9.trans hBridge8
  have hInt11 : (19179107373828640613789924468755424860050311098321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (83992901844442860447428673934542963762162257577582973061180085566980217881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127791907956759390960237739430431725838675921 : Int) * (11304508302299547206089 : Int) * (83992901844442860447428673934542963762162257577582973061180085566980217881 : Int) = (1444624684463886101115701201469580653925102875290037944474668882969 : Int) * 19179107373828640613789924468755424860050311098321 * 4379395777253825755644361 := rfl
  have hBridge15 : (q11EdgeS002G009082P02LogP2 * (q11EdgeS002G009082P02LogY ^ 2)) = N3.frac (1444624684463886101115701201469580653925102875290037944474668882969) (83992901844442860447428673934542963762162257577582973061180085566980217881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (83992901844442860447428673934542963762162257577582973061180085566980217881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (83992901844442860447428673934542963762162257577582973061180085566980217881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1444624684463886101115701201469580653925102875290037944474668882969 : Int) * 83992901844442860447428673934542963762162257577582973061180085566980217881 = (1444624684463886101115701201469580653925102875290037944474668882969 : Int) * 83992901844442860447428673934542963762162257577582973061180085566980217881 := rfl
  have hBridge19 : (q11EdgeS002G009082P02LogP2 * (q11EdgeS002G009082P02LogY ^ 2)) = q11EdgeS002G009082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P02LogY ^ 2) 2 q11EdgeS002G009082P02LogP2 q11EdgeS002G009082P02LogP3 q11EdgeS002G009082P02LogP2_exact hBridge19
theorem q11EdgeS002G009082P02LogP4_exact : (q11EdgeS002G009082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G009082P02LogP4 := by
  have hBridge1 : q11EdgeS002G009082P02LogP4 = N3.frac (16330771739228864137323215980972976743385267725726014778963940878026310487364750465198241) (367838159656848135740697816970462696895927199346057636226121933035879455345269706526734265329019041) := rfl
  have hBridge2 : q11EdgeS002G009082P02LogP3 = N3.frac (1444624684463886101115701201469580653925102875290037944474668882969) (83992901844442860447428673934542963762162257577582973061180085566980217881) := rfl
  have hBridge3 : q11EdgeS002G009082P02LogY = N3.frac (-106322661283) (2092700594269) := rfl
  have hInt4 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106322661283 : Int) * (-106322661283 : Int) * (4379395777253825755644361 : Int) = (11304508302299547206089 : Int) * 2092700594269 * 2092700594269 := rfl
  have hBridge8 : (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) = N3.frac (11304508302299547206089) (4379395777253825755644361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P02LogY ^ 2) = (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) := pow_two q11EdgeS002G009082P02LogY
  have hBridge10 : (q11EdgeS002G009082P02LogY ^ 2) = N3.frac (11304508302299547206089) (4379395777253825755644361) := hBridge9.trans hBridge8
  have hInt11 : (83992901844442860447428673934542963762162257577582973061180085566980217881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (367838159656848135740697816970462696895927199346057636226121933035879455345269706526734265329019041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1444624684463886101115701201469580653925102875290037944474668882969 : Int) * (11304508302299547206089 : Int) * (367838159656848135740697816970462696895927199346057636226121933035879455345269706526734265329019041 : Int) = (16330771739228864137323215980972976743385267725726014778963940878026310487364750465198241 : Int) * 83992901844442860447428673934542963762162257577582973061180085566980217881 * 4379395777253825755644361 := rfl
  have hBridge15 : (q11EdgeS002G009082P02LogP3 * (q11EdgeS002G009082P02LogY ^ 2)) = N3.frac (16330771739228864137323215980972976743385267725726014778963940878026310487364750465198241) (367838159656848135740697816970462696895927199346057636226121933035879455345269706526734265329019041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (367838159656848135740697816970462696895927199346057636226121933035879455345269706526734265329019041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (367838159656848135740697816970462696895927199346057636226121933035879455345269706526734265329019041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16330771739228864137323215980972976743385267725726014778963940878026310487364750465198241 : Int) * 367838159656848135740697816970462696895927199346057636226121933035879455345269706526734265329019041 = (16330771739228864137323215980972976743385267725726014778963940878026310487364750465198241 : Int) * 367838159656848135740697816970462696895927199346057636226121933035879455345269706526734265329019041 := rfl
  have hBridge19 : (q11EdgeS002G009082P02LogP3 * (q11EdgeS002G009082P02LogY ^ 2)) = q11EdgeS002G009082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P02LogY ^ 2) 3 q11EdgeS002G009082P02LogP3 q11EdgeS002G009082P02LogP4 q11EdgeS002G009082P02LogP3_exact hBridge19
theorem q11EdgeS002G009082P02LogP5_exact : (q11EdgeS002G009082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G009082P02LogP5 := by
  have hBridge1 : q11EdgeS002G009082P02LogP5 = N3.frac (184611344709071510766163568645928228207508453157253023905137055490428567658934246575114828398409578119067289449) (1610908883114019293622865370042934697735445878095411165320885742510843071131325929424143569846613589656771456432872993277801) := rfl
  have hBridge2 : q11EdgeS002G009082P02LogP4 = N3.frac (16330771739228864137323215980972976743385267725726014778963940878026310487364750465198241) (367838159656848135740697816970462696895927199346057636226121933035879455345269706526734265329019041) := rfl
  have hBridge3 : q11EdgeS002G009082P02LogY = N3.frac (-106322661283) (2092700594269) := rfl
  have hInt4 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106322661283 : Int) * (-106322661283 : Int) * (4379395777253825755644361 : Int) = (11304508302299547206089 : Int) * 2092700594269 * 2092700594269 := rfl
  have hBridge8 : (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) = N3.frac (11304508302299547206089) (4379395777253825755644361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P02LogY ^ 2) = (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) := pow_two q11EdgeS002G009082P02LogY
  have hBridge10 : (q11EdgeS002G009082P02LogY ^ 2) = N3.frac (11304508302299547206089) (4379395777253825755644361) := hBridge9.trans hBridge8
  have hInt11 : (367838159656848135740697816970462696895927199346057636226121933035879455345269706526734265329019041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1610908883114019293622865370042934697735445878095411165320885742510843071131325929424143569846613589656771456432872993277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16330771739228864137323215980972976743385267725726014778963940878026310487364750465198241 : Int) * (11304508302299547206089 : Int) * (1610908883114019293622865370042934697735445878095411165320885742510843071131325929424143569846613589656771456432872993277801 : Int) = (184611344709071510766163568645928228207508453157253023905137055490428567658934246575114828398409578119067289449 : Int) * 367838159656848135740697816970462696895927199346057636226121933035879455345269706526734265329019041 * 4379395777253825755644361 := rfl
  have hBridge15 : (q11EdgeS002G009082P02LogP4 * (q11EdgeS002G009082P02LogY ^ 2)) = N3.frac (184611344709071510766163568645928228207508453157253023905137055490428567658934246575114828398409578119067289449) (1610908883114019293622865370042934697735445878095411165320885742510843071131325929424143569846613589656771456432872993277801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1610908883114019293622865370042934697735445878095411165320885742510843071131325929424143569846613589656771456432872993277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1610908883114019293622865370042934697735445878095411165320885742510843071131325929424143569846613589656771456432872993277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (184611344709071510766163568645928228207508453157253023905137055490428567658934246575114828398409578119067289449 : Int) * 1610908883114019293622865370042934697735445878095411165320885742510843071131325929424143569846613589656771456432872993277801 = (184611344709071510766163568645928228207508453157253023905137055490428567658934246575114828398409578119067289449 : Int) * 1610908883114019293622865370042934697735445878095411165320885742510843071131325929424143569846613589656771456432872993277801 := rfl
  have hBridge19 : (q11EdgeS002G009082P02LogP4 * (q11EdgeS002G009082P02LogY ^ 2)) = q11EdgeS002G009082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P02LogY ^ 2) 4 q11EdgeS002G009082P02LogP4 q11EdgeS002G009082P02LogP5 q11EdgeS002G009082P02LogP4_exact hBridge19
theorem q11EdgeS002G009082P02LogP6_exact : (q11EdgeS002G009082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G009082P02LogP6 := by
  have hBridge1 : q11EdgeS002G009082P02LogP6 = N3.frac (2086940478962382480687714106031153135052995449096922077925331578516214957785172930003964501254062303364411981769521299931038218254961) (7054807560250212868519129189326193597822008576517732245521651213179936397181120983877151251972376356348058299154087455774501594022767238386232130161) := rfl
  have hBridge2 : q11EdgeS002G009082P02LogP5 = N3.frac (184611344709071510766163568645928228207508453157253023905137055490428567658934246575114828398409578119067289449) (1610908883114019293622865370042934697735445878095411165320885742510843071131325929424143569846613589656771456432872993277801) := rfl
  have hBridge3 : q11EdgeS002G009082P02LogY = N3.frac (-106322661283) (2092700594269) := rfl
  have hInt4 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106322661283 : Int) * (-106322661283 : Int) * (4379395777253825755644361 : Int) = (11304508302299547206089 : Int) * 2092700594269 * 2092700594269 := rfl
  have hBridge8 : (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) = N3.frac (11304508302299547206089) (4379395777253825755644361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P02LogY ^ 2) = (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) := pow_two q11EdgeS002G009082P02LogY
  have hBridge10 : (q11EdgeS002G009082P02LogY ^ 2) = N3.frac (11304508302299547206089) (4379395777253825755644361) := hBridge9.trans hBridge8
  have hInt11 : (1610908883114019293622865370042934697735445878095411165320885742510843071131325929424143569846613589656771456432872993277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7054807560250212868519129189326193597822008576517732245521651213179936397181120983877151251972376356348058299154087455774501594022767238386232130161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (184611344709071510766163568645928228207508453157253023905137055490428567658934246575114828398409578119067289449 : Int) * (11304508302299547206089 : Int) * (7054807560250212868519129189326193597822008576517732245521651213179936397181120983877151251972376356348058299154087455774501594022767238386232130161 : Int) = (2086940478962382480687714106031153135052995449096922077925331578516214957785172930003964501254062303364411981769521299931038218254961 : Int) * 1610908883114019293622865370042934697735445878095411165320885742510843071131325929424143569846613589656771456432872993277801 * 4379395777253825755644361 := rfl
  have hBridge15 : (q11EdgeS002G009082P02LogP5 * (q11EdgeS002G009082P02LogY ^ 2)) = N3.frac (2086940478962382480687714106031153135052995449096922077925331578516214957785172930003964501254062303364411981769521299931038218254961) (7054807560250212868519129189326193597822008576517732245521651213179936397181120983877151251972376356348058299154087455774501594022767238386232130161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7054807560250212868519129189326193597822008576517732245521651213179936397181120983877151251972376356348058299154087455774501594022767238386232130161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7054807560250212868519129189326193597822008576517732245521651213179936397181120983877151251972376356348058299154087455774501594022767238386232130161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2086940478962382480687714106031153135052995449096922077925331578516214957785172930003964501254062303364411981769521299931038218254961 : Int) * 7054807560250212868519129189326193597822008576517732245521651213179936397181120983877151251972376356348058299154087455774501594022767238386232130161 = (2086940478962382480687714106031153135052995449096922077925331578516214957785172930003964501254062303364411981769521299931038218254961 : Int) * 7054807560250212868519129189326193597822008576517732245521651213179936397181120983877151251972376356348058299154087455774501594022767238386232130161 := rfl
  have hBridge19 : (q11EdgeS002G009082P02LogP5 * (q11EdgeS002G009082P02LogY ^ 2)) = q11EdgeS002G009082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P02LogY ^ 2) 5 q11EdgeS002G009082P02LogP5 q11EdgeS002G009082P02LogP6 q11EdgeS002G009082P02LogP5_exact hBridge19
def q11EdgeS002G009082P02LogPositive : QI := ⟨((1412425952221 : Rat) / 1099511627776), ((1412425952223 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G009082P02LogPositive_exact : logPos q11EdgeS002G009082P02LogArgument q11EdgeS002G009082P02LogK = q11EdgeS002G009082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G009082P02LogArgument q11EdgeS002G009082P02LogK q11EdgeS002G009082P02LogDown q11EdgeS002G009082P02LogUp q11EdgeS002G009082P02LogY q11EdgeS002G009082P02LogH0 q11EdgeS002G009082P02LogP6 q11EdgeS002G009082P02LogPositive
    q11EdgeS002G009082P02LogDown_exact q11EdgeS002G009082P02LogUp_exact q11EdgeS002G009082P02LogY_exact q11EdgeS002G009082P02LogH0_exact q11EdgeS002G009082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P02LogDown = N3.frac (993188966493) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G009082P02LogUp = N3.frac (496594483247) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G009082P02LogY = N3.frac (-106322661283) (2092700594269) := rfl
  have hBridge7 : q11EdgeS002G009082P02LogH0 = N3.frac (5586609487233231150616463734755681330259502325356246902045808377619721935608715190194577093294335662526732365732805384784798028) (5581799279990076852403228507198768727653319967600599687836869097800071241470044345454657469518516088160713096539904921707580465) := rfl
  have hBridge8 : q11EdgeS002G009082P02LogP6 = N3.frac (2086940478962382480687714106031153135052995449096922077925331578516214957785172930003964501254062303364411981769521299931038218254961) (7054807560250212868519129189326193597822008576517732245521651213179936397181120983877151251972376356348058299154087455774501594022767238386232130161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (993188966493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993188966492 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G009082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2092700594269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2092700594268 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-106322661283 : Int) * 1 < (0 : Int) * 2092700594269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106322661282 rfl
  have hBridge16 : q11EdgeS002G009082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G009082P02LogY) = N3.frac (106322661283) (2092700594269) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-106322661283) (2092700594269))
  have hInt18 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5581799279990076852403228507198768727653319967600599687836869097800071241470044345454657469518516088160713096539904921707580465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11681034670325510149447217297829065060865195710008578792776991852094570967574898398894744815455238370992961492307870197330211557347635355085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-106322661283 : Int) * (5586609487233231150616463734755681330259502325356246902045808377619721935608715190194577093294335662526732365732805384784798028 : Int) * (11681034670325510149447217297829065060865195710008578792776991852094570967574898398894744815455238370992961492307870197330211557347635355085 : Int) = (-593983188231493148448638630313681460837067924231003101674334563883585453140370561589874943153764341269337161254602343007832562578610349924 : Int) * 2092700594269 * 5581799279990076852403228507198768727653319967600599687836869097800071241470044345454657469518516088160713096539904921707580465 := rfl
  have hBridge22 : (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogH0) = N3.frac (-593983188231493148448638630313681460837067924231003101674334563883585453140370561589874943153764341269337161254602343007832562578610349924) (11681034670325510149447217297829065060865195710008578792776991852094570967574898398894744815455238370992961492307870197330211557347635355085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11681034670325510149447217297829065060865195710008578792776991852094570967574898398894744815455238370992961492307870197330211557347635355085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11681034670325510149447217297829065060865195710008578792776991852094570967574898398894744815455238370992961492307870197330211557347635355085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-593983188231493148448638630313681460837067924231003101674334563883585453140370561589874943153764341269337161254602343007832562578610349924 : Int) * (11681034670325510149447217297829065060865195710008578792776991852094570967574898398894744815455238370992961492307870197330211557347635355085 : Int) = (-1187966376462986296897277260627362921674135848462006203348669127767170906280741123179749886307528682538674322509204686015665125157220699848 : Int) * 1 * 11681034670325510149447217297829065060865195710008578792776991852094570967574898398894744815455238370992961492307870197330211557347635355085 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogH0)) = N3.frac (-1187966376462986296897277260627362921674135848462006203348669127767170906280741123179749886307528682538674322509204686015665125157220699848) (11681034670325510149447217297829065060865195710008578792776991852094570967574898398894744815455238370992961492307870197330211557347635355085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7054807560250212868519129189326193597822008576517732245521651213179936397181120983877151251972376356348058299154087455774501594022767238386232130161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14763599973789054492283732816497309553849860532165873028819383307727797703608554699387300392693389359301706513244016198699697741468732778086731967335706458647309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (106322661283 : Int) * (2086940478962382480687714106031153135052995449096922077925331578516214957785172930003964501254062303364411981769521299931038218254961 : Int) * (14763599973789054492283732816497309553849860532165873028819383307727797703608554699387300392693389359301706513244016198699697741468732778086731967335706458647309 : Int) = (221889065662499179792853115795091442224143189388872514329099560788043242679811085316392185513991695008393166454147584145621627738050045737374963 : Int) * 2092700594269 * 7054807560250212868519129189326193597822008576517732245521651213179936397181120983877151251972376356348058299154087455774501594022767238386232130161 := rfl
  have hBridge32 : ((-q11EdgeS002G009082P02LogY) * q11EdgeS002G009082P02LogP6) = N3.frac (221889065662499179792853115795091442224143189388872514329099560788043242679811085316392185513991695008393166454147584145621627738050045737374963) (14763599973789054492283732816497309553849860532165873028819383307727797703608554699387300392693389359301706513244016198699697741468732778086731967335706458647309) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2092700594269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-106322661283 : Int) * (-106322661283 : Int) * (4379395777253825755644361 : Int) = (11304508302299547206089 : Int) * 2092700594269 * 2092700594269 := rfl
  have hBridge37 : (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) = N3.frac (11304508302299547206089) (4379395777253825755644361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G009082P02LogY ^ 2) = (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogY) := pow_two q11EdgeS002G009082P02LogY
  have hBridge39 : (q11EdgeS002G009082P02LogY ^ 2) = N3.frac (11304508302299547206089) (4379395777253825755644361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4379395777253825755644361 - (11304508302299547206089 : Int) * 1) * (4379395777253825755644361 : Int) = (4368091268951526208438272 : Int) * 1 * 4379395777253825755644361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G009082P02LogY ^ 2)) = N3.frac (4368091268951526208438272) (4379395777253825755644361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14763599973789054492283732816497309553849860532165873028819383307727797703608554699387300392693389359301706513244016198699697741468732778086731967335706458647309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4379395777253825755644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14725490780885694150631052851586614835423658769149789929378643942516199608949098578748612270148592199033500705528567114410704223036499292675308624713600695533568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4368091268951526208438272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (221889065662499179792853115795091442224143189388872514329099560788043242679811085316392185513991695008393166454147584145621627738050045737374963 : Int) * 4379395777253825755644361 * (14725490780885694150631052851586614835423658769149789929378643942516199608949098578748612270148592199033500705528567114410704223036499292675308624713600695533568 : Int) = (221889065662499179792853115795091442224143189388872514329099560788043242679811085316392185513991695008393166454147584145621627738050045737374963 : Int) * 14763599973789054492283732816497309553849860532165873028819383307727797703608554699387300392693389359301706513244016198699697741468732778086731967335706458647309 * (4368091268951526208438272 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G009082P02LogY) * q11EdgeS002G009082P02LogP6) / ((1 : Rat) - (q11EdgeS002G009082P02LogY ^ 2))) = N3.frac (221889065662499179792853115795091442224143189388872514329099560788043242679811085316392185513991695008393166454147584145621627738050045737374963) (14725490780885694150631052851586614835423658769149789929378643942516199608949098578748612270148592199033500705528567114410704223036499292675308624713600695533568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14725490780885694150631052851586614835423658769149789929378643942516199608949098578748612270148592199033500705528567114410704223036499292675308624713600695533568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7362745390442847075315526425793307417711829384574894964689321971258099804474549289374306135074296099516750352764283557205352111518249646337654312356800347766784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (221889065662499179792853115795091442224143189388872514329099560788043242679811085316392185513991695008393166454147584145621627738050045737374963 : Int) * (7362745390442847075315526425793307417711829384574894964689321971258099804474549289374306135074296099516750352764283557205352111518249646337654312356800347766784 : Int) = (221889065662499179792853115795091442224143189388872514329099560788043242679811085316392185513991695008393166454147584145621627738050045737374963 : Int) * 1 * 14725490780885694150631052851586614835423658769149789929378643942516199608949098578748612270148592199033500705528567114410704223036499292675308624713600695533568 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G009082P02LogY) * q11EdgeS002G009082P02LogP6) / ((1 : Rat) - (q11EdgeS002G009082P02LogY ^ 2)))) = N3.frac (221889065662499179792853115795091442224143189388872514329099560788043242679811085316392185513991695008393166454147584145621627738050045737374963) (7362745390442847075315526425793307417711829384574894964689321971258099804474549289374306135074296099516750352764283557205352111518249646337654312356800347766784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G009082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G009082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G009082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G009082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((496594483247 : Int) * 1099511627776 - (993188966493 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G009082P02LogUp - q11EdgeS002G009082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (993188966493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (993188966493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (993188966493 : Int) = (1 : Int) * 1099511627776 * (993188966493 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G009082P02LogUp - q11EdgeS002G009082P02LogDown) / q11EdgeS002G009082P02LogDown) = N3.frac (1) (993188966493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11681034670325510149447217297829065060865195710008578792776991852094570967574898398894744815455238370992961492307870197330211557347635355085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7362745390442847075315526425793307417711829384574894964689321971258099804474549289374306135074296099516750352764283557205352111518249646337654312356800347766784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8503970925961488371989433021791270067457162939184003684216166876803105274168104429227323586010811994941846657442747508572181688803578341519990730772104401670635520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1187966376462986296897277260627362921674135848462006203348669127767170906280741123179749886307528682538674322509204686015665125157220699848 : Int) * 7362745390442847075315526425793307417711829384574894964689321971258099804474549289374306135074296099516750352764283557205352111518249646337654312356800347766784 - (221889065662499179792853115795091442224143189388872514329099560788043242679811085316392185513991695008393166454147584145621627738050045737374963 : Int) * 11681034670325510149447217297829065060865195710008578792776991852094570967574898398894744815455238370992961492307870197330211557347635355085) * (8503970925961488371989433021791270067457162939184003684216166876803105274168104429227323586010811994941846657442747508572181688803578341519990730772104401670635520 : Int) = (-864857592805992308053309256571412412024499840427737039648889783771576048865583245529276692616848554783240370621625508162015754051535269433488525671532667826046041 : Int) * 11681034670325510149447217297829065060865195710008578792776991852094570967574898398894744815455238370992961492307870197330211557347635355085 * 7362745390442847075315526425793307417711829384574894964689321971258099804474549289374306135074296099516750352764283557205352111518249646337654312356800347766784 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082P02LogY) * q11EdgeS002G009082P02LogP6) / ((1 : Rat) - (q11EdgeS002G009082P02LogY ^ 2))))) = N3.frac (-864857592805992308053309256571412412024499840427737039648889783771576048865583245529276692616848554783240370621625508162015754051535269433488525671532667826046041) (8503970925961488371989433021791270067457162939184003684216166876803105274168104429227323586010811994941846657442747508572181688803578341519990730772104401670635520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G009082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8503970925961488371989433021791270067457162939184003684216166876803105274168104429227323586010811994941846657442747508572181688803578341519990730772104401670635520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (811001865955494725417083074740530974145618719023132675572983443908987548271952097819073065377312850469765344375872374398439568405492624427794526173792305152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-864857592805992308053309256571412412024499840427737039648889783771576048865583245529276692616848554783240370621625508162015754051535269433488525671532667826046041 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 8503970925961488371989433021791270067457162939184003684216166876803105274168104429227323586010811994941846657442747508572181688803578341519990730772104401670635520) * (811001865955494725417083074740530974145618719023132675572983443908987548271952097819073065377312850469765344375872374398439568405492624427794526173792305152000000000000000000000 : Int) = (1041808066271010767179735081719829913922386620215176906466288334967609659680400488058142552982047918322010273838649951641268185933327942320399380646566002388710636425309230417143 : Int) * 8503970925961488371989433021791270067457162939184003684216166876803105274168104429227323586010811994941846657442747508572181688803578341519990730772104401670635520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082P02LogY) * q11EdgeS002G009082P02LogP6) / ((1 : Rat) - (q11EdgeS002G009082P02LogY ^ 2))))) + ((q11EdgeS002G009082P02LogK : Rat) * L2.lo)) = N3.frac (1041808066271010767179735081719829913922386620215176906466288334967609659680400488058142552982047918322010273838649951641268185933327942320399380646566002388710636425309230417143) (811001865955494725417083074740530974145618719023132675572983443908987548271952097819073065377312850469765344375872374398439568405492624427794526173792305152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11681034670325510149447217297829065060865195710008578792776991852094570967574898398894744815455238370992961492307870197330211557347635355085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7362745390442847075315526425793307417711829384574894964689321971258099804474549289374306135074296099516750352764283557205352111518249646337654312356800347766784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8503970925961488371989433021791270067457162939184003684216166876803105274168104429227323586010811994941846657442747508572181688803578341519990730772104401670635520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1187966376462986296897277260627362921674135848462006203348669127767170906280741123179749886307528682538674322509204686015665125157220699848 : Int) * 7362745390442847075315526425793307417711829384574894964689321971258099804474549289374306135074296099516750352764283557205352111518249646337654312356800347766784 + (221889065662499179792853115795091442224143189388872514329099560788043242679811085316392185513991695008393166454147584145621627738050045737374963 : Int) * 11681034670325510149447217297829065060865195710008578792776991852094570967574898398894744815455238370992961492307870197330211557347635355085) * (8503970925961488371989433021791270067457162939184003684216166876803105274168104429227323586010811994941846657442747508572181688803578341519990730772104401670635520 : Int) = (-864857592805991795489567576198307090533802353766505501878122295476067948645597825149386102253241473917291833300810038773801244970615893047528450775927014489881511 : Int) * 11681034670325510149447217297829065060865195710008578792776991852094570967574898398894744815455238370992961492307870197330211557347635355085 * 7362745390442847075315526425793307417711829384574894964689321971258099804474549289374306135074296099516750352764283557205352111518249646337654312356800347766784 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P02LogY) * q11EdgeS002G009082P02LogP6) / ((1 : Rat) - (q11EdgeS002G009082P02LogY ^ 2))))) = N3.frac (-864857592805991795489567576198307090533802353766505501878122295476067948645597825149386102253241473917291833300810038773801244970615893047528450775927014489881511) (8503970925961488371989433021791270067457162939184003684216166876803105274168104429227323586010811994941846657442747508572181688803578341519990730772104401670635520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8503970925961488371989433021791270067457162939184003684216166876803105274168104429227323586010811994941846657442747508572181688803578341519990730772104401670635520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (993188966493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8503970925961488371989433021791270067457162939184003684216166876803105274168104429227323586010811994941846657442747508572181688803578341519990730772104401670635520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-864857592805991795489567576198307090533802353766505501878122295476067948645597825149386102253241473917291833300810038773801244970615893047528450775927014489881511 : Int) * 993188966493 + (1 : Int) * 8503970925961488371989433021791270067457162939184003684216166876803105274168104429227323586010811994941846657442747508572181688803578341519990730772104401670635520) * (8503970925961488371989433021791270067457162939184003684216166876803105274168104429227323586010811994941846657442747508572181688803578341519990730772104401670635520 : Int) = (-864857592797429506526582580739509544588649274089121435311444732460487559777159697976285683684063755896402949391638994992570369994881053554993953094344350417320871 : Int) * 8503970925961488371989433021791270067457162939184003684216166876803105274168104429227323586010811994941846657442747508572181688803578341519990730772104401670635520 * 993188966493 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P02LogY) * q11EdgeS002G009082P02LogP6) / ((1 : Rat) - (q11EdgeS002G009082P02LogY ^ 2))))) + ((q11EdgeS002G009082P02LogUp - q11EdgeS002G009082P02LogDown) / q11EdgeS002G009082P02LogDown)) = N3.frac (-864857592797429506526582580739509544588649274089121435311444732460487559777159697976285683684063755896402949391638994992570369994881053554993953094344350417320871) (8503970925961488371989433021791270067457162939184003684216166876803105274168104429227323586010811994941846657442747508572181688803578341519990730772104401670635520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G009082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8503970925961488371989433021791270067457162939184003684216166876803105274168104429227323586010811994941846657442747508572181688803578341519990730772104401670635520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (811001865955494725417083074740530974145618719023132675572983443908987548271952097819073065377312850469765344375872374398439568405492624427794526173792305152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-864857592797429506526582580739509544588649274089121435311444732460487559777159697976285683684063755896402949391638994992570369994881053554993953094344350417320871 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 8503970925961488371989433021791270067457162939184003684216166876803105274168104429227323586010811994941846657442747508572181688803578341519990730772104401670635520) * (811001865955494725417083074740530974145618719023132675572983443908987548271952097819073065377312850469765344375872374398439568405492624427794526173792305152000000000000000000000 : Int) = (1041808066271827379570609431093058544386924186627358583757429785581533352045747003838266952117744425560903026333653474243285500593547107254141802364667072229310187765559647058697 : Int) * 8503970925961488371989433021791270067457162939184003684216166876803105274168104429227323586010811994941846657442747508572181688803578341519990730772104401670635520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P02LogY) * q11EdgeS002G009082P02LogP6) / ((1 : Rat) - (q11EdgeS002G009082P02LogY ^ 2))))) + ((q11EdgeS002G009082P02LogUp - q11EdgeS002G009082P02LogDown) / q11EdgeS002G009082P02LogDown)) + ((q11EdgeS002G009082P02LogK : Rat) * L2.hi)) = N3.frac (1041808066271827379570609431093058544386924186627358583757429785581533352045747003838266952117744425560903026333653474243285500593547107254141802364667072229310187765559647058697) (811001865955494725417083074740530974145618719023132675572983443908987548271952097819073065377312850469765344375872374398439568405492624427794526173792305152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (811001865955494725417083074740530974145618719023132675572983443908987548271952097819073065377312850469765344375872374398439568405492624427794526173792305152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1412425952221 : Int) * 811001865955494725417083074740530974145618719023132675572983443908987548271952097819073065377312850469765344375872374398439568405492624427794526173792305152000000000000000000000 ≤ (1041808066271010767179735081719829913922386620215176906466288334967609659680400488058142552982047918322010273838649951641268185933327942320399380646566002388710636425309230417143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 608491428246583241565596573891026588141851585962179704177556822934391719790356019219340105287707016411990964070236470863844965506952655177912292036131999244669780110751425363968 rfl
  have hInt115 : (1041808066271010767179735081719829913922386620215176906466288334967609659680400488058142552982047918322010273838649951641268185933327942320399380646566002388710636425309230417143 : Int) * 1099511627776 < ((1412425952221 : Int)+1) * 811001865955494725417083074740530974145618719023132675572983443908987548271952097819073065377312850469765344375872374398439568405492624427794526173792305152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202510437708911483851486500849504386003767133060952971395426620974595828481596078599732960089605834057774380305635903534594602898539969249882234137660305907330219889248574636031 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082P02LogY) * q11EdgeS002G009082P02LogP6) / ((1 : Rat) - (q11EdgeS002G009082P02LogY ^ 2))))) + ((q11EdgeS002G009082P02LogK : Rat) * L2.lo))) = N3.frac (1412425952221) 1099511627776 := root129_rdn_cert (1412425952221 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (811001865955494725417083074740530974145618719023132675572983443908987548271952097819073065377312850469765344375872374398439568405492624427794526173792305152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1412425952223 : Int)-1) * 811001865955494725417083074740530974145618719023132675572983443908987548271952097819073065377312850469765344375872374398439568405492624427794526173792305152000000000000000000000 < (1041808066271827379570609431093058544386924186627358583757429785581533352045747003838266952117744425560903026333653474243285500593547107254141802364667072229310187765559647058697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 695364381443395563392050337821378302955813020763917658185726901899815431213052522863861221663131757612634062692428759859367786312009321523679669987013239986687809127989087567871 rfl
  have hInt119 : (1041808066271827379570609431093058544386924186627358583757429785581533352045747003838266952117744425560903026333653474243285500593547107254141802364667072229310187765559647058697 : Int) * 1099511627776 ≤ (1412425952223 : Int) * 811001865955494725417083074740530974145618719023132675572983443908987548271952097819073065377312850469765344375872374398439568405492624427794526173792305152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115637484512099162025032736919152671189805698259215017387256542009172117058899574955211843714181092857131281683443614539071782093483302904114856186779065165312190872010912432128 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P02LogY) * q11EdgeS002G009082P02LogP6) / ((1 : Rat) - (q11EdgeS002G009082P02LogY ^ 2))))) + ((q11EdgeS002G009082P02LogUp - q11EdgeS002G009082P02LogDown) / q11EdgeS002G009082P02LogDown)) + ((q11EdgeS002G009082P02LogK : Rat) * L2.hi))) = N3.frac (1412425952223) 1099511627776 := root129_rup_cert (1412425952223 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G009082P02LogPositive.lo = N3.frac (1412425952221) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G009082P02LogPositive.hi = N3.frac (1412425952223) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1412425952221 : Int) * 1099511627776 = (1412425952221 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082P02LogY) * q11EdgeS002G009082P02LogP6) / ((1 : Rat) - (q11EdgeS002G009082P02LogY ^ 2))))) + ((q11EdgeS002G009082P02LogK : Rat) * L2.lo))) = q11EdgeS002G009082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1412425952223 : Int) * 1099511627776 = (1412425952223 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G009082P02LogY * q11EdgeS002G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P02LogY) * q11EdgeS002G009082P02LogP6) / ((1 : Rat) - (q11EdgeS002G009082P02LogY ^ 2))))) + ((q11EdgeS002G009082P02LogUp - q11EdgeS002G009082P02LogDown) / q11EdgeS002G009082P02LogDown)) + ((q11EdgeS002G009082P02LogK : Rat) * L2.hi))) = q11EdgeS002G009082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G009082P02LogValue : QI := ⟨((1412425952221 : Rat) / 1099511627776), ((1412425952223 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G009082P02LogValue_exact : logI q11EdgeS002G009082P02LogArgument = q11EdgeS002G009082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G009082P02LogArgument q11EdgeS002G009082P02LogK q11EdgeS002G009082P02LogPositive q11EdgeS002G009082P02LogValue q11EdgeS002G009082P02LogK_exact q11EdgeS002G009082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P02LogArgument = N3.frac (356195393452999103095010981460523458209321) (98581687391410157710469410639008025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98581687391410157710469410639008025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98581687391410157710469410639008024999999 rfl
  have hInt7 : (0 : Int) * 98581687391410157710469410639008025000000 < (356195393452999103095010981460523458209321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356195393452999103095010981460523458209320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G009082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082P02LogPositive.lo = N3.frac (1412425952221) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G009082P02LogPositive.hi = N3.frac (1412425952223) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G009082P02LogValue.lo = N3.frac (1412425952221) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G009082P02LogValue.hi = N3.frac (1412425952223) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1412425952221 : Int) * 1099511627776 = (1412425952221 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G009082P02LogPositive.lo = q11EdgeS002G009082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1412425952223 : Int) * 1099511627776 = (1412425952223 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G009082P02LogPositive.hi = q11EdgeS002G009082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G009082P02AtanMagnitude : Rat := ((594789519101681894861 : Rat) / 49201843662500000000)
def q11EdgeS002G009082P02AtanReduced : Rat := ((49201843662500000000 : Rat) / 594789519101681894861)
def q11EdgeS002G009082P02AtanRatio : Rat := ((49201843662500000000 : Rat) / 594789519101681894861)
def q11EdgeS002G009082P02AtanDown : Rat := ((45476590859 : Rat) / 549755813888)
def q11EdgeS002G009082P02AtanUp : Rat := ((90953181719 : Rat) / 1099511627776)
def q11EdgeS002G009082P02AtanIndex : Nat := 0
theorem q11EdgeS002G009082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G009082P02AtanArgument = q11EdgeS002G009082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G009082P02AtanArgument = N3.frac (594789519101681894861) (49201843662500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt5 : (0 : Int) * 49201843662500000000 ≤ (594789519101681894861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 594789519101681894861 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G009082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G009082P02AtanMagnitude = N3.frac (594789519101681894861) (49201843662500000000) := rfl
  have hInt8 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (594789519101681894861 : Int) * 49201843662500000000 = (594789519101681894861 : Int) * 49201843662500000000 := rfl
  have hBridge11 : q11EdgeS002G009082P02AtanArgument = q11EdgeS002G009082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G009082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G009082P02AtanMagnitude = q11EdgeS002G009082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G009082P02AtanMagnitude = N3.frac (594789519101681894861) (49201843662500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt5 : (1 : Int) * 49201843662500000000 < (594789519101681894861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545587675439181894860 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G009082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (594789519101681894861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (594789519101681894861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 49201843662500000000 * (594789519101681894861 : Int) = (49201843662500000000 : Int) * 1 * (594789519101681894861 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G009082P02AtanMagnitude) = N3.frac (49201843662500000000) (594789519101681894861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G009082P02AtanReduced = N3.frac (49201843662500000000) (594789519101681894861) := rfl
  have hInt14 : (594789519101681894861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (594789519101681894861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (49201843662500000000 : Int) * 594789519101681894861 = (49201843662500000000 : Int) * 594789519101681894861 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G009082P02AtanMagnitude) = q11EdgeS002G009082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G009082P02AtanIndex_exact : atIdx q11EdgeS002G009082P02AtanReduced = q11EdgeS002G009082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G009082P02AtanReduced = N3.frac (49201843662500000000) (594789519101681894861) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (594789519101681894861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 594789519101681894860 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (49201843662500000000 : Int) * 8 < (1 : Int) * 594789519101681894861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201174769801681894860 rfl
  have hBridge13 : q11EdgeS002G009082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G009082P02AtanIndex]
theorem q11EdgeS002G009082P02AtanRatio_exact : (q11EdgeS002G009082P02AtanReduced - (q11EdgeS002G009082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G009082P02AtanReduced * ((q11EdgeS002G009082P02AtanIndex : Rat) / 4)) = q11EdgeS002G009082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G009082P02AtanReduced = N3.frac (49201843662500000000) (594789519101681894861) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G009082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G009082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G009082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G009082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (594789519101681894861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (594789519101681894861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((49201843662500000000 : Int) * 1 - (0 : Int) * 594789519101681894861) * (594789519101681894861 : Int) = (49201843662500000000 : Int) * 594789519101681894861 * 1 := rfl
  have hBridge16 : (q11EdgeS002G009082P02AtanReduced - ((q11EdgeS002G009082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (49201843662500000000) (594789519101681894861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (594789519101681894861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49201843662500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 594789519101681894861 * 1 := rfl
  have hBridge22 : (q11EdgeS002G009082P02AtanReduced * ((q11EdgeS002G009082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G009082P02AtanReduced * ((q11EdgeS002G009082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (594789519101681894861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (594789519101681894861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (49201843662500000000 : Int) * 1 * (594789519101681894861 : Int) = (49201843662500000000 : Int) * 594789519101681894861 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082P02AtanReduced - ((q11EdgeS002G009082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082P02AtanReduced * ((q11EdgeS002G009082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (49201843662500000000) (594789519101681894861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G009082P02AtanRatio = N3.frac (49201843662500000000) (594789519101681894861) := rfl
  have hInt35 : (594789519101681894861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (594789519101681894861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (49201843662500000000 : Int) * 594789519101681894861 = (49201843662500000000 : Int) * 594789519101681894861 := rfl
  have hBridge38 : ((q11EdgeS002G009082P02AtanReduced - ((q11EdgeS002G009082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082P02AtanReduced * ((q11EdgeS002G009082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G009082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G009082P02AtanDown_exact : rdn q11EdgeS002G009082P02AtanRatio = q11EdgeS002G009082P02AtanDown := by
  have hBridge1 : q11EdgeS002G009082P02AtanRatio = N3.frac (49201843662500000000) (594789519101681894861) := rfl
  have hInt2 : 0 < (594789519101681894861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (90953181718 : Int) * 594789519101681894861 ≤ (49201843662500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118539066876896648802 rfl
  have hInt4 : (49201843662500000000 : Int) * 1099511627776 < ((90953181718 : Int)+1) * 594789519101681894861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 476250452224785246058 rfl
  have hBridge5 : (rdn q11EdgeS002G009082P02AtanRatio) = N3.frac (90953181718) 1099511627776 := root129_rdn_cert (90953181718 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082P02AtanDown = N3.frac (45476590859) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90953181718 : Int) * 549755813888 = (45476590859 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G009082P02AtanRatio) = q11EdgeS002G009082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G009082P02AtanUp_exact : rup q11EdgeS002G009082P02AtanRatio = q11EdgeS002G009082P02AtanUp := by
  have hBridge1 : q11EdgeS002G009082P02AtanRatio = N3.frac (49201843662500000000) (594789519101681894861) := rfl
  have hInt2 : 0 < (594789519101681894861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((90953181719 : Int)-1) * 594789519101681894861 < (49201843662500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118539066876896648801 rfl
  have hInt4 : (49201843662500000000 : Int) * 1099511627776 ≤ (90953181719 : Int) * 594789519101681894861 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 476250452224785246059 rfl
  have hBridge5 : (rup q11EdgeS002G009082P02AtanRatio) = N3.frac (90953181719) 1099511627776 := root129_rup_cert (90953181719 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082P02AtanUp = N3.frac (90953181719) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90953181719 : Int) * 1099511627776 = (90953181719 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G009082P02AtanRatio) = q11EdgeS002G009082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G009082P02AtanH0 : Rat := ((1245419986496862127374587577938623132155834312934187593037413003625207621383670193430180727222052653895142907227976096731 : Rat) / (495 * 2 ^ 390))
def q11EdgeS002G009082P02AtanH1 : Rat := ((1371085513140849075366075181926100590230140391148532765630398642305664309806308679083033366767629 : Rat) / (495 * 2 ^ 312))
def q11EdgeS002G009082P02AtanH2 : Rat := ((2719803611572525151885019693616629311013117582986074023070021427357961931 : Rat) / (495 * 2 ^ 234))
def q11EdgeS002G009082P02AtanH3 : Rat := ((8995181911719185377859830469688537832114469918479 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G009082P02AtanH4 : Rat := ((3305932921094818289221055 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G009082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082P02AtanP1 : Rat := ((2068120316156882357881 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G009082P02AtanP2 : Rat := ((4277121642100843039135969695006302162810161 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G009082P02AtanP3 : Rat := ((8845602162703039338120916866960394137654382729787284006665228841 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G009082P02AtanP4 : Rat := ((18293769541327412054277187244877367329424659327668929661948873585397875776392524845921 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G009082P02AtanP5 : Rat := ((37833716447511192177329009914161617388702702072262910982321339483987187370150870987713182645046962705053401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G009082P02AtanP6 : Rat := ((78244677620816686823001126822559754377031826988990476288650749351418240528977802072607231568498519817917030268140963502898203281 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G009082P02AtanH6_exact : hsum (-q11EdgeS002G009082P02AtanDown ^ 2) 6 0 = q11EdgeS002G009082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G009082P02AtanDown = N3.frac (45476590859) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45476590859 : Int) * (45476590859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2068120316156882357881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P02AtanDown ^ 2) = (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) := pow_two q11EdgeS002G009082P02AtanDown
  have hBridge8 : (q11EdgeS002G009082P02AtanDown ^ 2) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P02AtanDown ^ 2)) = N3.frac (-2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G009082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G009082P02AtanH5_exact : hsum (-q11EdgeS002G009082P02AtanDown ^ 2) 5 1 = q11EdgeS002G009082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G009082P02AtanDown = N3.frac (45476590859) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45476590859 : Int) * (45476590859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2068120316156882357881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P02AtanDown ^ 2) = (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) := pow_two q11EdgeS002G009082P02AtanDown
  have hBridge8 : (q11EdgeS002G009082P02AtanDown ^ 2) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P02AtanDown ^ 2)) = N3.frac (-2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2068120316156882357881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P02AtanDown ^ 2)) * q11EdgeS002G009082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082P02AtanDown ^ 2)) * q11EdgeS002G009082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082P02AtanDown ^ 2)) * q11EdgeS002G009082P02AtanH6)) = q11EdgeS002G009082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P02AtanDown ^ 2) 5 0 q11EdgeS002G009082P02AtanH6 q11EdgeS002G009082P02AtanH5 q11EdgeS002G009082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a9dcafd23da44234 : q11EdgeS002G009082P02AtanH4 = N3.frac (3305932921094818289221055) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G009082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P02AtanH4_exact : hsum (-q11EdgeS002G009082P02AtanDown ^ 2) 4 2 = q11EdgeS002G009082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G009082P02AtanDown = N3.frac (45476590859) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45476590859 : Int) * (45476590859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2068120316156882357881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P02AtanDown ^ 2) = (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) := pow_two q11EdgeS002G009082P02AtanDown
  have hBridge8 : (q11EdgeS002G009082P02AtanDown ^ 2) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P02AtanDown ^ 2)) = N3.frac (-2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P02AtanH4 = N3.frac (3305932921094818289221055) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a9dcafd23da44234
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2068120316156882357881 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2068120316156882357881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P02AtanDown ^ 2)) * q11EdgeS002G009082P02AtanH5) = N3.frac (-2068120316156882357881) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2068120316156882357881 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3305932921094818289221055 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082P02AtanDown ^ 2)) * q11EdgeS002G009082P02AtanH5)) = N3.frac (3305932921094818289221055) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3305932921094818289221055 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3305932921094818289221055 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082P02AtanDown ^ 2)) * q11EdgeS002G009082P02AtanH5)) = q11EdgeS002G009082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P02AtanDown ^ 2) 4 1 q11EdgeS002G009082P02AtanH5 q11EdgeS002G009082P02AtanH4 q11EdgeS002G009082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3c65c11d78b9ad5e : q11EdgeS002G009082P02AtanH3 = N3.frac (8995181911719185377859830469688537832114469918479) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G009082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P02AtanH3_exact : hsum (-q11EdgeS002G009082P02AtanDown ^ 2) 3 3 = q11EdgeS002G009082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G009082P02AtanDown = N3.frac (45476590859) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45476590859 : Int) * (45476590859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2068120316156882357881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P02AtanDown ^ 2) = (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) := pow_two q11EdgeS002G009082P02AtanDown
  have hBridge8 : (q11EdgeS002G009082P02AtanDown ^ 2) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P02AtanDown ^ 2)) = N3.frac (-2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P02AtanH3 = N3.frac (8995181911719185377859830469688537832114469918479) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3c65c11d78b9ad5e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P02AtanH4 = N3.frac (3305932921094818289221055) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a9dcafd23da44234
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2068120316156882357881 : Int) * (3305932921094818289221055 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6837067037968061217924204677637621715230384455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P02AtanDown ^ 2)) * q11EdgeS002G009082P02AtanH4) = N3.frac (-6837067037968061217924204677637621715230384455) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6837067037968061217924204677637621715230384455 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8995181911719185377859830469688537832114469918479 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082P02AtanDown ^ 2)) * q11EdgeS002G009082P02AtanH4)) = N3.frac (8995181911719185377859830469688537832114469918479) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8995181911719185377859830469688537832114469918479 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8995181911719185377859830469688537832114469918479 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082P02AtanDown ^ 2)) * q11EdgeS002G009082P02AtanH4)) = q11EdgeS002G009082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P02AtanDown ^ 2) 3 2 q11EdgeS002G009082P02AtanH4 q11EdgeS002G009082P02AtanH3 q11EdgeS002G009082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_28e42f9b392e8d99 : q11EdgeS002G009082P02AtanH2 = N3.frac (2719803611572525151885019693616629311013117582986074023070021427357961931) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G009082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P02AtanH2_exact : hsum (-q11EdgeS002G009082P02AtanDown ^ 2) 2 4 = q11EdgeS002G009082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G009082P02AtanDown = N3.frac (45476590859) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45476590859 : Int) * (45476590859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2068120316156882357881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P02AtanDown ^ 2) = (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) := pow_two q11EdgeS002G009082P02AtanDown
  have hBridge8 : (q11EdgeS002G009082P02AtanDown ^ 2) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P02AtanDown ^ 2)) = N3.frac (-2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P02AtanH2 = N3.frac (2719803611572525151885019693616629311013117582986074023070021427357961931) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_28e42f9b392e8d99
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P02AtanH3 = N3.frac (8995181911719185377859830469688537832114469918479) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3c65c11d78b9ad5e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2068120316156882357881 : Int) * (8995181911719185377859830469688537832114469918479 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-2657588351307621587828725569014553631504313998679810554867633053311857 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P02AtanDown ^ 2)) * q11EdgeS002G009082P02AtanH3) = N3.frac (-2657588351307621587828725569014553631504313998679810554867633053311857) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-2657588351307621587828725569014553631504313998679810554867633053311857 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2719803611572525151885019693616629311013117582986074023070021427357961931 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082P02AtanDown ^ 2)) * q11EdgeS002G009082P02AtanH3)) = N3.frac (2719803611572525151885019693616629311013117582986074023070021427357961931) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2719803611572525151885019693616629311013117582986074023070021427357961931 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2719803611572525151885019693616629311013117582986074023070021427357961931 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082P02AtanDown ^ 2)) * q11EdgeS002G009082P02AtanH3)) = q11EdgeS002G009082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P02AtanDown ^ 2) 2 3 q11EdgeS002G009082P02AtanH3 q11EdgeS002G009082P02AtanH2 q11EdgeS002G009082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_851a82503e930f6e : q11EdgeS002G009082P02AtanH1 = N3.frac (1371085513140849075366075181926100590230140391148532765630398642305664309806308679083033366767629) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G009082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P02AtanH1_exact : hsum (-q11EdgeS002G009082P02AtanDown ^ 2) 1 5 = q11EdgeS002G009082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G009082P02AtanDown = N3.frac (45476590859) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45476590859 : Int) * (45476590859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2068120316156882357881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P02AtanDown ^ 2) = (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) := pow_two q11EdgeS002G009082P02AtanDown
  have hBridge8 : (q11EdgeS002G009082P02AtanDown ^ 2) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P02AtanDown ^ 2)) = N3.frac (-2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P02AtanH1 = N3.frac (1371085513140849075366075181926100590230140391148532765630398642305664309806308679083033366767629) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_851a82503e930f6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P02AtanH2 = N3.frac (2719803611572525151885019693616629311013117582986074023070021427357961931) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_28e42f9b392e8d99
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2068120316156882357881 : Int) * (2719803611572525151885019693616629311013117582986074023070021427357961931 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-5624881105050001177591152128493546134884008026653589999530518986000747825744800423953915828211 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P02AtanDown ^ 2)) * q11EdgeS002G009082P02AtanH2) = N3.frac (-5624881105050001177591152128493546134884008026653589999530518986000747825744800423953915828211) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-5624881105050001177591152128493546134884008026653589999530518986000747825744800423953915828211 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1371085513140849075366075181926100590230140391148532765630398642305664309806308679083033366767629 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082P02AtanDown ^ 2)) * q11EdgeS002G009082P02AtanH2)) = N3.frac (1371085513140849075366075181926100590230140391148532765630398642305664309806308679083033366767629) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1371085513140849075366075181926100590230140391148532765630398642305664309806308679083033366767629 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1371085513140849075366075181926100590230140391148532765630398642305664309806308679083033366767629 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082P02AtanDown ^ 2)) * q11EdgeS002G009082P02AtanH2)) = q11EdgeS002G009082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P02AtanDown ^ 2) 1 4 q11EdgeS002G009082P02AtanH2 q11EdgeS002G009082P02AtanH1 q11EdgeS002G009082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_18567f456f368ab2 : q11EdgeS002G009082P02AtanH0 = N3.frac (1245419986496862127374587577938623132155834312934187593037413003625207621383670193430180727222052653895142907227976096731) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G009082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P02AtanH0_exact : hsum (-q11EdgeS002G009082P02AtanDown ^ 2) 0 6 = q11EdgeS002G009082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G009082P02AtanDown = N3.frac (45476590859) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45476590859 : Int) * (45476590859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2068120316156882357881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P02AtanDown ^ 2) = (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) := pow_two q11EdgeS002G009082P02AtanDown
  have hBridge8 : (q11EdgeS002G009082P02AtanDown ^ 2) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P02AtanDown ^ 2)) = N3.frac (-2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P02AtanH0 = N3.frac (1245419986496862127374587577938623132155834312934187593037413003625207621383670193430180727222052653895142907227976096731) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_18567f456f368ab2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P02AtanH1 = N3.frac (1371085513140849075366075181926100590230140391148532765630398642305664309806308679083033366767629) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_851a82503e930f6e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2068120316156882357881 : Int) * (1371085513140849075366075181926100590230140391148532765630398642305664309806308679083033366767629 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-2835569804914974070412412433926553189091827154157757403188931421296844337361438739423227732701473605611067504943834149 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P02AtanDown ^ 2)) * q11EdgeS002G009082P02AtanH1) = N3.frac (-2835569804914974070412412433926553189091827154157757403188931421296844337361438739423227732701473605611067504943834149) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-2835569804914974070412412433926553189091827154157757403188931421296844337361438739423227732701473605611067504943834149 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1245419986496862127374587577938623132155834312934187593037413003625207621383670193430180727222052653895142907227976096731 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082P02AtanDown ^ 2)) * q11EdgeS002G009082P02AtanH1)) = N3.frac (1245419986496862127374587577938623132155834312934187593037413003625207621383670193430180727222052653895142907227976096731) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1245419986496862127374587577938623132155834312934187593037413003625207621383670193430180727222052653895142907227976096731 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1245419986496862127374587577938623132155834312934187593037413003625207621383670193430180727222052653895142907227976096731 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082P02AtanDown ^ 2)) * q11EdgeS002G009082P02AtanH1)) = q11EdgeS002G009082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P02AtanDown ^ 2) 0 5 q11EdgeS002G009082P02AtanH1 q11EdgeS002G009082P02AtanH0 q11EdgeS002G009082P02AtanH1_exact hBridge33
theorem q11EdgeS002G009082P02AtanP0_exact : (q11EdgeS002G009082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G009082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G009082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0c13921328eedc3e : q11EdgeS002G009082P02AtanP1 = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G009082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P02AtanP1_exact : (q11EdgeS002G009082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G009082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G009082P02AtanP1 = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0c13921328eedc3e
  have hBridge2 : q11EdgeS002G009082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082P02AtanDown = N3.frac (45476590859) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45476590859 : Int) * (45476590859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2068120316156882357881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P02AtanDown ^ 2) = (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) := pow_two q11EdgeS002G009082P02AtanDown
  have hBridge10 : (q11EdgeS002G009082P02AtanDown ^ 2) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2068120316156882357881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2068120316156882357881 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P02AtanP0 * (q11EdgeS002G009082P02AtanDown ^ 2)) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2068120316156882357881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2068120316156882357881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P02AtanP0 * (q11EdgeS002G009082P02AtanDown ^ 2)) = q11EdgeS002G009082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P02AtanDown ^ 2) 0 q11EdgeS002G009082P02AtanP0 q11EdgeS002G009082P02AtanP1 q11EdgeS002G009082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_69319236b340ccf4 : q11EdgeS002G009082P02AtanP2 = N3.frac (4277121642100843039135969695006302162810161) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G009082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P02AtanP2_exact : (q11EdgeS002G009082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G009082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G009082P02AtanP2 = N3.frac (4277121642100843039135969695006302162810161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_69319236b340ccf4
  have hBridge2 : q11EdgeS002G009082P02AtanP1 = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0c13921328eedc3e
  have hBridge3 : q11EdgeS002G009082P02AtanDown = N3.frac (45476590859) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45476590859 : Int) * (45476590859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2068120316156882357881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P02AtanDown ^ 2) = (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) := pow_two q11EdgeS002G009082P02AtanDown
  have hBridge10 : (q11EdgeS002G009082P02AtanDown ^ 2) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2068120316156882357881 : Int) * (2068120316156882357881 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4277121642100843039135969695006302162810161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P02AtanP1 * (q11EdgeS002G009082P02AtanDown ^ 2)) = N3.frac (4277121642100843039135969695006302162810161) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4277121642100843039135969695006302162810161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4277121642100843039135969695006302162810161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P02AtanP1 * (q11EdgeS002G009082P02AtanDown ^ 2)) = q11EdgeS002G009082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P02AtanDown ^ 2) 1 q11EdgeS002G009082P02AtanP1 q11EdgeS002G009082P02AtanP2 q11EdgeS002G009082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_13804e4f82cf1290 : q11EdgeS002G009082P02AtanP3 = N3.frac (8845602162703039338120916866960394137654382729787284006665228841) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G009082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P02AtanP3_exact : (q11EdgeS002G009082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G009082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G009082P02AtanP3 = N3.frac (8845602162703039338120916866960394137654382729787284006665228841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_13804e4f82cf1290
  have hBridge2 : q11EdgeS002G009082P02AtanP2 = N3.frac (4277121642100843039135969695006302162810161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_69319236b340ccf4
  have hBridge3 : q11EdgeS002G009082P02AtanDown = N3.frac (45476590859) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45476590859 : Int) * (45476590859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2068120316156882357881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P02AtanDown ^ 2) = (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) := pow_two q11EdgeS002G009082P02AtanDown
  have hBridge10 : (q11EdgeS002G009082P02AtanDown ^ 2) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4277121642100843039135969695006302162810161 : Int) * (2068120316156882357881 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (8845602162703039338120916866960394137654382729787284006665228841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P02AtanP2 * (q11EdgeS002G009082P02AtanDown ^ 2)) = N3.frac (8845602162703039338120916866960394137654382729787284006665228841) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8845602162703039338120916866960394137654382729787284006665228841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (8845602162703039338120916866960394137654382729787284006665228841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P02AtanP2 * (q11EdgeS002G009082P02AtanDown ^ 2)) = q11EdgeS002G009082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P02AtanDown ^ 2) 2 q11EdgeS002G009082P02AtanP2 q11EdgeS002G009082P02AtanP3 q11EdgeS002G009082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_be61e6aebd1dee7c : q11EdgeS002G009082P02AtanP4 = N3.frac (18293769541327412054277187244877367329424659327668929661948873585397875776392524845921) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G009082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P02AtanP4_exact : (q11EdgeS002G009082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G009082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G009082P02AtanP4 = N3.frac (18293769541327412054277187244877367329424659327668929661948873585397875776392524845921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_be61e6aebd1dee7c
  have hBridge2 : q11EdgeS002G009082P02AtanP3 = N3.frac (8845602162703039338120916866960394137654382729787284006665228841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_13804e4f82cf1290
  have hBridge3 : q11EdgeS002G009082P02AtanDown = N3.frac (45476590859) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45476590859 : Int) * (45476590859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2068120316156882357881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P02AtanDown ^ 2) = (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) := pow_two q11EdgeS002G009082P02AtanDown
  have hBridge10 : (q11EdgeS002G009082P02AtanDown ^ 2) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8845602162703039338120916866960394137654382729787284006665228841 : Int) * (2068120316156882357881 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (18293769541327412054277187244877367329424659327668929661948873585397875776392524845921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P02AtanP3 * (q11EdgeS002G009082P02AtanDown ^ 2)) = N3.frac (18293769541327412054277187244877367329424659327668929661948873585397875776392524845921) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18293769541327412054277187244877367329424659327668929661948873585397875776392524845921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (18293769541327412054277187244877367329424659327668929661948873585397875776392524845921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P02AtanP3 * (q11EdgeS002G009082P02AtanDown ^ 2)) = q11EdgeS002G009082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P02AtanDown ^ 2) 3 q11EdgeS002G009082P02AtanP3 q11EdgeS002G009082P02AtanP4 q11EdgeS002G009082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d196ad26518839ff : q11EdgeS002G009082P02AtanP5 = N3.frac (37833716447511192177329009914161617388702702072262910982321339483987187370150870987713182645046962705053401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G009082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P02AtanP5_exact : (q11EdgeS002G009082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G009082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G009082P02AtanP5 = N3.frac (37833716447511192177329009914161617388702702072262910982321339483987187370150870987713182645046962705053401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d196ad26518839ff
  have hBridge2 : q11EdgeS002G009082P02AtanP4 = N3.frac (18293769541327412054277187244877367329424659327668929661948873585397875776392524845921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_be61e6aebd1dee7c
  have hBridge3 : q11EdgeS002G009082P02AtanDown = N3.frac (45476590859) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45476590859 : Int) * (45476590859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2068120316156882357881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P02AtanDown ^ 2) = (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) := pow_two q11EdgeS002G009082P02AtanDown
  have hBridge10 : (q11EdgeS002G009082P02AtanDown ^ 2) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18293769541327412054277187244877367329424659327668929661948873585397875776392524845921 : Int) * (2068120316156882357881 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (37833716447511192177329009914161617388702702072262910982321339483987187370150870987713182645046962705053401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P02AtanP4 * (q11EdgeS002G009082P02AtanDown ^ 2)) = N3.frac (37833716447511192177329009914161617388702702072262910982321339483987187370150870987713182645046962705053401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37833716447511192177329009914161617388702702072262910982321339483987187370150870987713182645046962705053401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (37833716447511192177329009914161617388702702072262910982321339483987187370150870987713182645046962705053401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P02AtanP4 * (q11EdgeS002G009082P02AtanDown ^ 2)) = q11EdgeS002G009082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P02AtanDown ^ 2) 4 q11EdgeS002G009082P02AtanP4 q11EdgeS002G009082P02AtanP5 q11EdgeS002G009082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9c7a0837df9d562b : q11EdgeS002G009082P02AtanP6 = N3.frac (78244677620816686823001126822559754377031826988990476288650749351418240528977802072607231568498519817917030268140963502898203281) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G009082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P02AtanP6_exact : (q11EdgeS002G009082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G009082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G009082P02AtanP6 = N3.frac (78244677620816686823001126822559754377031826988990476288650749351418240528977802072607231568498519817917030268140963502898203281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9c7a0837df9d562b
  have hBridge2 : q11EdgeS002G009082P02AtanP5 = N3.frac (37833716447511192177329009914161617388702702072262910982321339483987187370150870987713182645046962705053401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d196ad26518839ff
  have hBridge3 : q11EdgeS002G009082P02AtanDown = N3.frac (45476590859) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45476590859 : Int) * (45476590859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2068120316156882357881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P02AtanDown ^ 2) = (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanDown) := pow_two q11EdgeS002G009082P02AtanDown
  have hBridge10 : (q11EdgeS002G009082P02AtanDown ^ 2) = N3.frac (2068120316156882357881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37833716447511192177329009914161617388702702072262910982321339483987187370150870987713182645046962705053401 : Int) * (2068120316156882357881 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (78244677620816686823001126822559754377031826988990476288650749351418240528977802072607231568498519817917030268140963502898203281 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P02AtanP5 * (q11EdgeS002G009082P02AtanDown ^ 2)) = N3.frac (78244677620816686823001126822559754377031826988990476288650749351418240528977802072607231568498519817917030268140963502898203281) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78244677620816686823001126822559754377031826988990476288650749351418240528977802072607231568498519817917030268140963502898203281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (78244677620816686823001126822559754377031826988990476288650749351418240528977802072607231568498519817917030268140963502898203281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P02AtanP5 * (q11EdgeS002G009082P02AtanDown ^ 2)) = q11EdgeS002G009082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P02AtanDown ^ 2) 5 q11EdgeS002G009082P02AtanP5 q11EdgeS002G009082P02AtanP6 q11EdgeS002G009082P02AtanP5_exact hBridge19
def q11EdgeS002G009082P02AtanSeries : QI := ⟨((222529066228810374759376795613955147845487123925027823073505894469872736486509411380288738708263215123637132281169424950485823456844353407110745062259906283 : Rat) / (6435 * 2 ^ 507)), ((222529066231266101081228232546480160680290740081074142412437395920722813274695177941496271215433039289399997825425684428360380533850958492253665130306513173 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS002G009082P02AtanShifted : QI := ⟨((222529066228810374759376795613955147845487123925027823073505894469872736486509411380288738708263215123637132281169424950485823456844353407110745062259906283 : Rat) / (6435 * 2 ^ 507)), ((222529066231266101081228232546480160680290740081074142412437395920722813274695177941496271215433039289399997825425684428360380533850958492253665130306513173 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS002G009082P02AtanPositive : QI := ⟨((76536053109334055662963873225191249575227025771182869494872228368203000380471234647883120167726311097491526882987082807940267105242866441659429201999341518654579972559103 : Rat) / (122737884521484375 * 2 ^ 507)), ((76536053109380894925646455485553578743780682093728132855609466680986696265503769318361457454375687696852834505753410916893452545247549907265876048339619787330399907557121 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS002G009082P02AtanValue : QI := ⟨((818181128037 : Rat) / 549755813888), ((409090564019 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_d49cca5b6294f060 : q11EdgeS002G009082P02AtanSeries.lo = N3.frac (222529066228810374759376795613955147845487123925027823073505894469872736486509411380288738708263215123637132281169424950485823456844353407110745062259906283) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95316b054a87fadb : q11EdgeS002G009082P02AtanSeries.hi = N3.frac (222529066231266101081228232546480160680290740081074142412437395920722813274695177941496271215433039289399997825425684428360380533850958492253665130306513173) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P02AtanSeries_exact : atser q11EdgeS002G009082P02AtanRatio = q11EdgeS002G009082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G009082P02AtanRatio q11EdgeS002G009082P02AtanDown q11EdgeS002G009082P02AtanUp q11EdgeS002G009082P02AtanH0 q11EdgeS002G009082P02AtanP6 q11EdgeS002G009082P02AtanSeries
    q11EdgeS002G009082P02AtanDown_exact q11EdgeS002G009082P02AtanUp_exact q11EdgeS002G009082P02AtanH0_exact q11EdgeS002G009082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P02AtanDown = N3.frac (45476590859) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G009082P02AtanUp = N3.frac (90953181719) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G009082P02AtanH0 = N3.frac (1245419986496862127374587577938623132155834312934187593037413003625207621383670193430180727222052653895142907227976096731) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_18567f456f368ab2
  have hBridge7 : q11EdgeS002G009082P02AtanP6 = N3.frac (78244677620816686823001126822559754377031826988990476288650749351418240528977802072607231568498519817917030268140963502898203281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9c7a0837df9d562b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (45476590859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45476590859 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G009082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (45476590859 : Int) * (1245419986496862127374587577938623132155834312934187593037413003625207621383670193430180727222052653895142907227976096731 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (56637455173539103653946463115778538794843963679101420962116428245669850776593748850417718714304372183344546679342462789667494381929 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanH0) = N3.frac (56637455173539103653946463115778538794843963679101420962116428245669850776593748850417718714304372183344546679342462789667494381929) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (45476590859 : Int) * (78244677620816686823001126822559754377031826988990476288650749351418240528977802072607231568498519817917030268140963502898203281 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3558301191056234008089558795005520640883810822799593787626510913398206935925975238349041281445276018706515963112565659759353051336248408379 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanP6) = N3.frac (3558301191056234008089558795005520640883810822799593787626510913398206935925975238349041281445276018706515963112565659759353051336248408379) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3558301191056234008089558795005520640883810822799593787626510913398206935925975238349041281445276018706515963112565659759353051336248408379 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3558301191056234008089558795005520640883810822799593787626510913398206935925975238349041281445276018706515963112565659759353051336248408379 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanP6) / (13 : Rat)) = N3.frac (3558301191056234008089558795005520640883810822799593787626510913398206935925975238349041281445276018706515963112565659759353051336248408379) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((56637455173539103653946463115778538794843963679101420962116428245669850776593748850417718714304372183344546679342462789667494381929 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3558301191056234008089558795005520640883810822799593787626510913398206935925975238349041281445276018706515963112565659759353051336248408379 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (222529066228810374759376795613955147845487123925027823073505894469872736486509411380288738708263215123637132281169424950485823456844353407110745062259906283 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanH0) - ((q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanP6) / (13 : Rat))) = N3.frac (222529066228810374759376795613955147845487123925027823073505894469872736486509411380288738708263215123637132281169424950485823456844353407110745062259906283) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((56637455173539103653946463115778538794843963679101420962116428245669850776593748850417718714304372183344546679342462789667494381929 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3558301191056234008089558795005520640883810822799593787626510913398206935925975238349041281445276018706515963112565659759353051336248408379 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (222529066228813897477555941285623156508694179390462298046220466067722486732313675605155305423749180674505763104427944401289304896847515166631567948184201493 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanH0) + ((q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanP6) / (13 : Rat))) = N3.frac (222529066228813897477555941285623156508694179390462298046220466067722486732313675605155305423749180674505763104427944401289304896847515166631567948184201493) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((90953181719 : Int) * 549755813888 - (45476590859 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G009082P02AtanUp - q11EdgeS002G009082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((222529066228813897477555941285623156508694179390462298046220466067722486732313675605155305423749180674505763104427944401289304896847515166631567948184201493 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (222529066231266101081228232546480160680290740081074142412437395920722813274695177941496271215433039289399997825425684428360380533850958492253665130306513173 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanH0) + ((q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G009082P02AtanUp - q11EdgeS002G009082P02AtanDown)) = N3.frac (222529066231266101081228232546480160680290740081074142412437395920722813274695177941496271215433039289399997825425684428360380533850958492253665130306513173) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G009082P02AtanSeries.lo = N3.frac (222529066228810374759376795613955147845487123925027823073505894469872736486509411380288738708263215123637132281169424950485823456844353407110745062259906283) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d49cca5b6294f060
  have hBridge52 : q11EdgeS002G009082P02AtanSeries.hi = N3.frac (222529066231266101081228232546480160680290740081074142412437395920722813274695177941496271215433039289399997825425684428360380533850958492253665130306513173) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_95316b054a87fadb
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (222529066228810374759376795613955147845487123925027823073505894469872736486509411380288738708263215123637132281169424950485823456844353407110745062259906283 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (222529066228810374759376795613955147845487123925027823073505894469872736486509411380288738708263215123637132281169424950485823456844353407110745062259906283 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanH0) - ((q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanP6) / (13 : Rat))) = q11EdgeS002G009082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (222529066231266101081228232546480160680290740081074142412437395920722813274695177941496271215433039289399997825425684428360380533850958492253665130306513173 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (222529066231266101081228232546480160680290740081074142412437395920722813274695177941496271215433039289399997825425684428360380533850958492253665130306513173 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanH0) + ((q11EdgeS002G009082P02AtanDown * q11EdgeS002G009082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G009082P02AtanUp - q11EdgeS002G009082P02AtanDown)) = q11EdgeS002G009082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e5d990c4c0525632 : q11EdgeS002G009082P02AtanShifted.lo = N3.frac (222529066228810374759376795613955147845487123925027823073505894469872736486509411380288738708263215123637132281169424950485823456844353407110745062259906283) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_afeb8143c9e5f2a1 : q11EdgeS002G009082P02AtanShifted.hi = N3.frac (222529066231266101081228232546480160680290740081074142412437395920722813274695177941496271215433039289399997825425684428360380533850958492253665130306513173) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P02AtanShifted_exact : atanS q11EdgeS002G009082P02AtanReduced = q11EdgeS002G009082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G009082P02AtanReduced q11EdgeS002G009082P02AtanRatio q11EdgeS002G009082P02AtanIndex q11EdgeS002G009082P02AtanSeries q11EdgeS002G009082P02AtanShifted
    q11EdgeS002G009082P02AtanIndex_exact q11EdgeS002G009082P02AtanRatio_exact q11EdgeS002G009082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P02AtanSeries.lo = N3.frac (222529066228810374759376795613955147845487123925027823073505894469872736486509411380288738708263215123637132281169424950485823456844353407110745062259906283) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d49cca5b6294f060
  have hBridge5 : q11EdgeS002G009082P02AtanSeries.hi = N3.frac (222529066231266101081228232546480160680290740081074142412437395920722813274695177941496271215433039289399997825425684428360380533850958492253665130306513173) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_95316b054a87fadb
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (222529066228810374759376795613955147845487123925027823073505894469872736486509411380288738708263215123637132281169424950485823456844353407110745062259906283 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (222529066228810374759376795613955147845487123925027823073505894469872736486509411380288738708263215123637132281169424950485823456844353407110745062259906283 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G009082P02AtanSeries.lo) = N3.frac (222529066228810374759376795613955147845487123925027823073505894469872736486509411380288738708263215123637132281169424950485823456844353407110745062259906283) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (222529066231266101081228232546480160680290740081074142412437395920722813274695177941496271215433039289399997825425684428360380533850958492253665130306513173 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (222529066231266101081228232546480160680290740081074142412437395920722813274695177941496271215433039289399997825425684428360380533850958492253665130306513173 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G009082P02AtanSeries.hi) = N3.frac (222529066231266101081228232546480160680290740081074142412437395920722813274695177941496271215433039289399997825425684428360380533850958492253665130306513173) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G009082P02AtanShifted.lo = N3.frac (222529066228810374759376795613955147845487123925027823073505894469872736486509411380288738708263215123637132281169424950485823456844353407110745062259906283) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e5d990c4c0525632
  have hBridge17 : q11EdgeS002G009082P02AtanShifted.hi = N3.frac (222529066231266101081228232546480160680290740081074142412437395920722813274695177941496271215433039289399997825425684428360380533850958492253665130306513173) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_afeb8143c9e5f2a1
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (222529066228810374759376795613955147845487123925027823073505894469872736486509411380288738708263215123637132281169424950485823456844353407110745062259906283 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (222529066228810374759376795613955147845487123925027823073505894469872736486509411380288738708263215123637132281169424950485823456844353407110745062259906283 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G009082P02AtanSeries.lo) = q11EdgeS002G009082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (222529066231266101081228232546480160680290740081074142412437395920722813274695177941496271215433039289399997825425684428360380533850958492253665130306513173 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (222529066231266101081228232546480160680290740081074142412437395920722813274695177941496271215433039289399997825425684428360380533850958492253665130306513173 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G009082P02AtanSeries.hi) = q11EdgeS002G009082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G009082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f8d124a2cc11114c : q11EdgeS002G009082P02AtanPositive.lo = N3.frac (76536053109334055662963873225191249575227025771182869494872228368203000380471234647883120167726311097491526882987082807940267105242866441659429201999341518654579972559103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f303babcff4099c2 : q11EdgeS002G009082P02AtanPositive.hi = N3.frac (76536053109380894925646455485553578743780682093728132855609466680986696265503769318361457454375687696852834505753410916893452545247549907265876048339619787330399907557121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P02AtanPositive_exact : atanP q11EdgeS002G009082P02AtanMagnitude = q11EdgeS002G009082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G009082P02AtanMagnitude q11EdgeS002G009082P02AtanReduced q11EdgeS002G009082P02AtanShifted q11EdgeS002G009082P02AtanPositive
    q11EdgeS002G009082P02AtanReduced_exact q11EdgeS002G009082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P02AtanMagnitude = N3.frac (594789519101681894861) (49201843662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt7 : (1 : Int) * 49201843662500000000 < (594789519101681894861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545587675439181894860 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G009082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G009082P02AtanShifted.lo = N3.frac (222529066228810374759376795613955147845487123925027823073505894469872736486509411380288738708263215123637132281169424950485823456844353407110745062259906283) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e5d990c4c0525632
  have hBridge24 : q11EdgeS002G009082P02AtanShifted.hi = N3.frac (222529066231266101081228232546480160680290740081074142412437395920722813274695177941496271215433039289399997825425684428360380533850958492253665130306513173) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_afeb8143c9e5f2a1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (222529066231266101081228232546480160680290740081074142412437395920722813274695177941496271215433039289399997825425684428360380533850958492253665130306513173 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (76536053109334055662963873225191249575227025771182869494872228368203000380471234647883120167726311097491526882987082807940267105242866441659429201999341518654579972559103 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082P02AtanShifted.hi) = N3.frac (76536053109334055662963873225191249575227025771182869494872228368203000380471234647883120167726311097491526882987082807940267105242866441659429201999341518654579972559103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (222529066228810374759376795613955147845487123925027823073505894469872736486509411380288738708263215123637132281169424950485823456844353407110745062259906283 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (76536053109380894925646455485553578743780682093728132855609466680986696265503769318361457454375687696852834505753410916893452545247549907265876048339619787330399907557121 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082P02AtanShifted.lo) = N3.frac (76536053109380894925646455485553578743780682093728132855609466680986696265503769318361457454375687696852834505753410916893452545247549907265876048339619787330399907557121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G009082P02AtanPositive.lo = N3.frac (76536053109334055662963873225191249575227025771182869494872228368203000380471234647883120167726311097491526882987082807940267105242866441659429201999341518654579972559103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f8d124a2cc11114c
  have hBridge46 : q11EdgeS002G009082P02AtanPositive.hi = N3.frac (76536053109380894925646455485553578743780682093728132855609466680986696265503769318361457454375687696852834505753410916893452545247549907265876048339619787330399907557121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f303babcff4099c2
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (76536053109334055662963873225191249575227025771182869494872228368203000380471234647883120167726311097491526882987082807940267105242866441659429201999341518654579972559103 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (76536053109334055662963873225191249575227025771182869494872228368203000380471234647883120167726311097491526882987082807940267105242866441659429201999341518654579972559103 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082P02AtanShifted.hi) = q11EdgeS002G009082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (76536053109380894925646455485553578743780682093728132855609466680986696265503769318361457454375687696852834505753410916893452545247549907265876048339619787330399907557121 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (76536053109380894925646455485553578743780682093728132855609466680986696265503769318361457454375687696852834505753410916893452545247549907265876048339619787330399907557121 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082P02AtanShifted.lo) = q11EdgeS002G009082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G009082P02AtanValue_exact : atanI q11EdgeS002G009082P02AtanArgument = q11EdgeS002G009082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G009082P02AtanArgument q11EdgeS002G009082P02AtanMagnitude q11EdgeS002G009082P02AtanPositive q11EdgeS002G009082P02AtanValue
    q11EdgeS002G009082P02AtanMagnitude_exact q11EdgeS002G009082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P02AtanArgument = N3.frac (594789519101681894861) (49201843662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt7 : (0 : Int) * 49201843662500000000 ≤ (594789519101681894861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 594789519101681894861 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G009082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082P02AtanPositive.lo = N3.frac (76536053109334055662963873225191249575227025771182869494872228368203000380471234647883120167726311097491526882987082807940267105242866441659429201999341518654579972559103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f8d124a2cc11114c
  have hBridge10 : q11EdgeS002G009082P02AtanPositive.hi = N3.frac (76536053109380894925646455485553578743780682093728132855609466680986696265503769318361457454375687696852834505753410916893452545247549907265876048339619787330399907557121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f303babcff4099c2
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1636362256074 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (76536053109334055662963873225191249575227025771182869494872228368203000380471234647883120167726311097491526882987082807940267105242866441659429201999341518654579972559103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14047952305629138472497389261323611108339622574116158481210308238938495916769599012859854362466397756200130268888643109856825553031143595063268726270695106028751896444928 rfl
  have hInt13 : (76536053109334055662963873225191249575227025771182869494872228368203000380471234647883120167726311097491526882987082807940267105242866441659429201999341518654579972559103 : Int) * 1099511627776 < ((1636362256074 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37378484612856391150390490863397093346040483788889510269583099851146027959851691906754020256960343579898394663632961033073626219119179901758433117082904893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS002G009082P02AtanPositive.lo) = N3.frac (1636362256074) 1099511627776 := root129_rdn_cert (1636362256074 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1636362256076 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (76536053109380894925646455485553578743780682093728132855609466680986696265503769318361457454375687696852834505753410916893452545247549907265876048339619787330399907557121 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14121829343097282343615496803758241452176121413923674438050192494329122296940710683057157482434402679783980493987841486858680113458103117462674467466943887170034410192895 rfl
  have hInt17 : (76536053109380894925646455485553578743780682093728132855609466680986696265503769318361457454375687696852834505753410916893452545247549907265876048339619787330399907557121 : Int) * 1099511627776 ≤ (1636362256076 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37304607575388247279272383320962463002203984949081994312743215595755401579680580236556717136992338656314544438533762656071771658692220379359027375886656112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS002G009082P02AtanPositive.hi) = N3.frac (1636362256076) 1099511627776 := root129_rup_cert (1636362256076 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G009082P02AtanValue.lo = N3.frac (818181128037) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G009082P02AtanValue.hi = N3.frac (409090564019) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1636362256074 : Int) * 549755813888 = (818181128037 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G009082P02AtanPositive.lo) = q11EdgeS002G009082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1636362256076 : Int) * 274877906944 = (409090564019 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G009082P02AtanPositive.hi) = q11EdgeS002G009082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G009082P02 : EV := ⟨⟨((-244313714319 : Rat) / 549755813888), ((-488627428635 : Rat) / 1099511627776)⟩, ⟨((1412425952221 : Rat) / 2199023255552), ((1412425952223 : Rat) / 2199023255552)⟩, ⟨((818181128037 : Rat) / 549755813888), ((409090564019 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G009082P02AtU_exact : edge q11EdgeS002G009082P02U q11EdgeS002G009082Y = q11EdgeS002G009082P02 := by
  refine q11Edge082_exact q11EdgeS002G009082P02U q11EdgeS002G009082Y q11EdgeS002G009082P02LogArgument q11EdgeS002G009082P02AtanArgument q11EdgeS002G009082P02LogValue q11EdgeS002G009082P02AtanValue q11EdgeS002G009082P02
    q11EdgeS002G009082P02LogArgument_exact q11EdgeS002G009082P02AtanArgument_exact q11EdgeS002G009082P02LogValue_exact q11EdgeS002G009082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P02U = N3.frac (594789519101681894861) (313977208394829445000) := rfl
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
  have hInt18 : (0 : Int) * 313977208394829445000 ≤ (594789519101681894861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 594789519101681894861 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G009082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62795441678965889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62795441678965888 rfl
  have hInt22 : (0 : Int) * 62795441678965889 ≤ (9840368732500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9840368732500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G009082P02LogValue.lo = N3.frac (1412425952221) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G009082P02LogValue.hi = N3.frac (1412425952223) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1412425952221 : Int) * (2199023255552 : Int) = (1412425952221 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P02LogValue.lo) = N3.frac (1412425952221) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1412425952223 : Int) * (2199023255552 : Int) = (1412425952223 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P02LogValue.hi) = N3.frac (1412425952223) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G009082P02AtanValue.lo = N3.frac (818181128037) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G009082P02AtanValue.hi = N3.frac (409090564019) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1412425952221 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-786597303331 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P02LogValue.lo) - (1 : Rat)) = N3.frac (-786597303331) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (594789519101681894861 : Int) * (-786597303331 : Int) * (690443182973526590347689328640000 : Int) = (-467859831774925292084248867081991 : Int) * 313977208394829445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P02LogValue.lo) - (1 : Rat))) = N3.frac (-467859831774925292084248867081991) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1078817473396135297418264576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9840368732500000 : Int) * (818181128037 : Int) * (1078817473396135297418264576 : Int) = (251600124683027309471953125 : Int) * 62795441678965889 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G009082Y * q11EdgeS002G009082P02AtanValue.lo) = N3.frac (251600124683027309471953125) (1078817473396135297418264576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1078817473396135297418264576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-467859831774925292084248867081991 : Int) * 1078817473396135297418264576 + (251600124683027309471953125 : Int) * 690443182973526590347689328640000) * (690443182973526590347689328640000 : Int) = (-306835751977787814022198867081991 : Int) * 690443182973526590347689328640000 * 1078817473396135297418264576 := rfl
  have hBridge57 : ((q11EdgeS002G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P02AtanValue.lo)) = N3.frac (-306835751977787814022198867081991) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1412425952223 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-786597303329 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P02LogValue.hi) - (1 : Rat)) = N3.frac (-786597303329) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (594789519101681894861 : Int) * (-786597303329 : Int) * (690443182973526590347689328640000 : Int) = (-467859831773735713046045503292269 : Int) * 313977208394829445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P02LogValue.hi) - (1 : Rat))) = N3.frac (-467859831773735713046045503292269) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (539408736698067648709132288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9840368732500000 : Int) * (409090564019 : Int) * (539408736698067648709132288 : Int) = (125800062341667410497421875 : Int) * 62795441678965889 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G009082Y * q11EdgeS002G009082P02AtanValue.hi) = N3.frac (125800062341667410497421875) (539408736698067648709132288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (539408736698067648709132288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-467859831773735713046045503292269 : Int) * 539408736698067648709132288 + (125800062341667410497421875 : Int) * 690443182973526590347689328640000) * (690443182973526590347689328640000 : Int) = (-306835751976401427609345503292269 : Int) * 690443182973526590347689328640000 * 539408736698067648709132288 := rfl
  have hBridge77 : ((q11EdgeS002G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P02AtanValue.hi)) = N3.frac (-306835751976401427609345503292269) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (690443182973526590347689328640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-488627428638 : Int) * 690443182973526590347689328640000 ≤ (-306835751977787814022198867081991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19949877226392894132741927337984 rfl
  have hInt80 : (-306835751977787814022198867081991 : Int) * 1099511627776 < ((-488627428638 : Int)+1) * 690443182973526590347689328640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 670493305747133696214947401302015 rfl
  have hBridge81 : (rdn ((q11EdgeS002G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P02AtanValue.lo))) = N3.frac (-488627428638) 1099511627776 := root129_rdn_cert (-488627428638 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (690443182973526590347689328640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-488627428635 : Int)-1) * 690443182973526590347689328640000 < (-306835751976401427609345503292269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163411492802271302671695668576255 rfl
  have hInt84 : (-306835751976401427609345503292269 : Int) * 1099511627776 ≤ (-488627428635 : Int) * 690443182973526590347689328640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 527031690171255287675993660063744 rfl
  have hBridge85 : (rup ((q11EdgeS002G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P02AtanValue.hi))) = N3.frac (-488627428635) 1099511627776 := root129_rup_cert (-488627428635 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G009082P02.g.lo = N3.frac (-244313714319) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-488627428638 : Int) * 549755813888 = (-244313714319 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P02AtanValue.lo))) = q11EdgeS002G009082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G009082P02.g.hi = N3.frac (-488627428635) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-488627428635 : Int) * 1099511627776 = (-488627428635 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P02AtanValue.hi))) = q11EdgeS002G009082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G009082P02.l.lo = N3.frac (1412425952221) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1412425952221 : Int) * 2199023255552 = (1412425952221 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P02LogValue.lo) = q11EdgeS002G009082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G009082P02.l.hi = N3.frac (1412425952223) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1412425952223 : Int) * 2199023255552 = (1412425952223 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P02LogValue.hi) = q11EdgeS002G009082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G009082P02.a.lo = N3.frac (818181128037) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (818181128037 : Int) * 549755813888 = (818181128037 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G009082P02AtanValue.lo = q11EdgeS002G009082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G009082P02.a.hi = N3.frac (409090564019) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (409090564019 : Int) * 274877906944 = (409090564019 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G009082P02AtanValue.hi = q11EdgeS002G009082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G009082P02_exact : edge (q11EdgeS002G009082X - pinnedEdge 2) q11EdgeS002G009082Y = q11EdgeS002G009082P02 := by
  rw [q11EdgeS002G009082P02U_exact]
  exact q11EdgeS002G009082P02AtU_exact

end Li2Lean.P0.Q11Data
end
