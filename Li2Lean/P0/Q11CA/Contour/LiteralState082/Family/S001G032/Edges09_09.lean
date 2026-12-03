/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G032.Coordinates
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
def q11EdgeS001G032082F00U : Rat := ((14537419279887861484029 : Rat) / 5015492509685138605000)
def q11EdgeS001G032082F00LogArgument : Rat := ((211742780669454485944200268405004178222072841 : Rat) / 25155165114707730163477834798061346025000000)
def q11EdgeS001G032082F00AtanArgument : Rat := ((2076774182841123069147 : Rat) / 91050709150000000000)
theorem q11EdgeS001G032082F00U_exact : q11EdgeS001G032082X + frequencyEdge 0 = q11EdgeS001G032082F00U := by
  have hBridge1 : q11EdgeS001G032082X = N3.frac (12029673025045292181529) (5015492509685138605000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029673025045292181529 : Int) * 2 + (1 : Int) * 5015492509685138605000) * (5015492509685138605000 : Int) = (14537419279887861484029 : Int) * 5015492509685138605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G032082X + frequencyEdge 0) = N3.frac (14537419279887861484029) (5015492509685138605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G032082F00U = N3.frac (14537419279887861484029) (5015492509685138605000) := rfl
  have hInt9 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14537419279887861484029 : Int) * 5015492509685138605000 = (14537419279887861484029 : Int) * 5015492509685138605000 := rfl
  have hBridge12 : (q11EdgeS001G032082X + frequencyEdge 0) = q11EdgeS001G032082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G032082F00LogArgument_exact : q11EdgeS001G032082F00U ^ 2 + q11EdgeS001G032082Y ^ 2 = q11EdgeS001G032082F00LogArgument := by
  have hBridge1 : q11EdgeS001G032082F00U = N3.frac (14537419279887861484029) (5015492509685138605000) := rfl
  have hInt2 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14537419279887861484029 : Int) * (14537419279887861484029 : Int) * (25155165114707730163477834798061346025000000 : Int) = (211336559319255309151797768405004178222072841 : Int) * 5015492509685138605000 * 5015492509685138605000 := rfl
  have hBridge6 : (q11EdgeS001G032082F00U * q11EdgeS001G032082F00U) = N3.frac (211336559319255309151797768405004178222072841) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F00U ^ 2) = (q11EdgeS001G032082F00U * q11EdgeS001G032082F00U) := pow_two q11EdgeS001G032082F00U
  have hBridge8 : (q11EdgeS001G032082F00U ^ 2) = N3.frac (211336559319255309151797768405004178222072841) (25155165114707730163477834798061346025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt10 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006206604588309206539113391922453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127470992810000000 : Int) * (127470992810000000 : Int) * (1006206604588309206539113391922453841 : Int) = (16248854007967071696100000000000000 : Int) * 1003098501937027721 * 1003098501937027721 := rfl
  have hBridge14 : (q11EdgeS001G032082Y * q11EdgeS001G032082Y) = N3.frac (16248854007967071696100000000000000) (1006206604588309206539113391922453841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G032082Y ^ 2) = (q11EdgeS001G032082Y * q11EdgeS001G032082Y) := pow_two q11EdgeS001G032082Y
  have hBridge16 : (q11EdgeS001G032082Y ^ 2) = N3.frac (16248854007967071696100000000000000) (1006206604588309206539113391922453841) := hBridge15.trans hBridge14
  have hInt17 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006206604588309206539113391922453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211336559319255309151797768405004178222072841 : Int) * 1006206604588309206539113391922453841 + (16248854007967071696100000000000000 : Int) * 25155165114707730163477834798061346025000000) * (25155165114707730163477834798061346025000000 : Int) = (211742780669454485944200268405004178222072841 : Int) * 25155165114707730163477834798061346025000000 * 1006206604588309206539113391922453841 := rfl
  have hBridge21 : ((q11EdgeS001G032082F00U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = N3.frac (211742780669454485944200268405004178222072841) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G032082F00LogArgument = N3.frac (211742780669454485944200268405004178222072841) (25155165114707730163477834798061346025000000) := rfl
  have hInt23 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211742780669454485944200268405004178222072841 : Int) * 25155165114707730163477834798061346025000000 = (211742780669454485944200268405004178222072841 : Int) * 25155165114707730163477834798061346025000000 := rfl
  have hBridge26 : ((q11EdgeS001G032082F00U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = q11EdgeS001G032082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G032082F00AtanArgument_exact : q11EdgeS001G032082F00U / q11EdgeS001G032082Y = q11EdgeS001G032082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G032082F00U = N3.frac (14537419279887861484029) (5015492509685138605000) := rfl
  have hBridge2 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91050709150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (127470992810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14537419279887861484029 : Int) * 1003098501937027721 * (91050709150000000000 : Int) = (2076774182841123069147 : Int) * 5015492509685138605000 * (127470992810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G032082F00U / q11EdgeS001G032082Y) = N3.frac (2076774182841123069147) (91050709150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G032082F00AtanArgument = N3.frac (2076774182841123069147) (91050709150000000000) := rfl
  have hInt10 : (91050709150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (91050709150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2076774182841123069147 : Int) * 91050709150000000000 = (2076774182841123069147 : Int) * 91050709150000000000 := rfl
  have hBridge13 : (q11EdgeS001G032082F00U / q11EdgeS001G032082Y) = q11EdgeS001G032082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G032082F00LogK : Int := 3
def q11EdgeS001G032082F00LogDown : Rat := ((1156887901461 : Rat) / 1099511627776)
def q11EdgeS001G032082F00LogUp : Rat := ((578443950731 : Rat) / 549755813888)
def q11EdgeS001G032082F00LogY : Rat := ((57376273685 : Rat) / 2256399529237)
theorem q11EdgeS001G032082F00LogK_exact : logRed q11EdgeS001G032082F00LogArgument = q11EdgeS001G032082F00LogK := by
  have hBridge1 : q11EdgeS001G032082F00LogArgument = N3.frac (211742780669454485944200268405004178222072841) (25155165114707730163477834798061346025000000) := rfl
  have hInt2 : (25155165114707730163477834798061346025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2337081017794165472962556152218784968248761 : Int) * 211742780669454485944200268405004178222072841 + (-19672303127447989212752244962166001556780766 : Int) * 25155165114707730163477834798061346025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G032082F00LogArgument.num = (211742780669454485944200268405004178222072841 : Int) ∧ q11EdgeS001G032082F00LogArgument.den = (25155165114707730163477834798061346025000000 : Nat) := N3.canonical hInt2 (2337081017794165472962556152218784968248761) (-19672303127447989212752244962166001556780766) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211742780669454485944200268405004178222072841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211742780669454485944200268405004178222072841 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211742780669454485944200268405004178222072841 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25155165114707730163477834798061346025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25155165114707730163477834798061346025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25155165114707730163477834798061346025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (201241320917661841307822678384490768200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211742780669454485944200268405004178222072841 : Int) * 1 * (201241320917661841307822678384490768200000000 : Int) = (211742780669454485944200268405004178222072841 : Int) * 25155165114707730163477834798061346025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G032082F00LogArgument / pow2z (3 : Int)) = N3.frac (211742780669454485944200268405004178222072841) (201241320917661841307822678384490768200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (201241320917661841307822678384490768200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201241320917661841307822678384490768199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211742780669454485944200268405004178222072841 : Int) * 3 ≤ (4 : Int) * 201241320917661841307822678384490768200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169736941662283907398689908322950538133781477 rfl
  have hBridge42 : (q11EdgeS001G032082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (201241320917661841307822678384490768200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201241320917661841307822678384490768199999999 rfl
  have hInt45 : (2 : Int) * 201241320917661841307822678384490768200000000 ≤ (211742780669454485944200268405004178222072841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 232745700173039775216955448446030998266218523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G032082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G032082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G032082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211742780669454485944200268405004178222072841 : Int) - (Nat.log2 25155165114707730163477834798061346025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G032082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G032082F00LogDown_exact : rdn (q11EdgeS001G032082F00LogArgument / pow2z q11EdgeS001G032082F00LogK) = q11EdgeS001G032082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G032082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G032082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F00LogArgument = N3.frac (211742780669454485944200268405004178222072841) (25155165114707730163477834798061346025000000) := rfl
  have hInt10 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201241320917661841307822678384490768200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211742780669454485944200268405004178222072841 : Int) * 1 * (201241320917661841307822678384490768200000000 : Int) = (211742780669454485944200268405004178222072841 : Int) * 25155165114707730163477834798061346025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F00LogArgument / pow2z q11EdgeS001G032082F00LogK) = N3.frac (211742780669454485944200268405004178222072841) (201241320917661841307822678384490768200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201241320917661841307822678384490768200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1156887901461 : Int) * 201241320917661841307822678384490768200000000 ≤ (211742780669454485944200268405004178222072841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14998481008767301184396709006726680550831616 rfl
  have hInt18 : (211742780669454485944200268405004178222072841 : Int) * 1099511627776 < ((1156887901461 : Int)+1) * 201241320917661841307822678384490768200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186242839908894540123425969377764087649168383 rfl
  have hBridge19 : (rdn (q11EdgeS001G032082F00LogArgument / pow2z q11EdgeS001G032082F00LogK)) = N3.frac (1156887901461) 1099511627776 := root129_rdn_cert (1156887901461 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082F00LogDown = N3.frac (1156887901461) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1156887901461 : Int) * 1099511627776 = (1156887901461 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G032082F00LogArgument / pow2z q11EdgeS001G032082F00LogK)) = q11EdgeS001G032082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082F00LogUp_exact : rup (q11EdgeS001G032082F00LogArgument / pow2z q11EdgeS001G032082F00LogK) = q11EdgeS001G032082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G032082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G032082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F00LogArgument = N3.frac (211742780669454485944200268405004178222072841) (25155165114707730163477834798061346025000000) := rfl
  have hInt10 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201241320917661841307822678384490768200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211742780669454485944200268405004178222072841 : Int) * 1 * (201241320917661841307822678384490768200000000 : Int) = (211742780669454485944200268405004178222072841 : Int) * 25155165114707730163477834798061346025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F00LogArgument / pow2z q11EdgeS001G032082F00LogK) = N3.frac (211742780669454485944200268405004178222072841) (201241320917661841307822678384490768200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201241320917661841307822678384490768200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1156887901462 : Int)-1) * 201241320917661841307822678384490768200000000 < (211742780669454485944200268405004178222072841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14998481008767301184396709006726680550831615 rfl
  have hInt18 : (211742780669454485944200268405004178222072841 : Int) * 1099511627776 ≤ (1156887901462 : Int) * 201241320917661841307822678384490768200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186242839908894540123425969377764087649168384 rfl
  have hBridge19 : (rup (q11EdgeS001G032082F00LogArgument / pow2z q11EdgeS001G032082F00LogK)) = N3.frac (1156887901462) 1099511627776 := root129_rup_cert (1156887901462 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082F00LogUp = N3.frac (578443950731) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1156887901462 : Int) * 549755813888 = (578443950731 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G032082F00LogArgument / pow2z q11EdgeS001G032082F00LogK)) = q11EdgeS001G032082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082F00LogY_exact : logCoordinate q11EdgeS001G032082F00LogDown = q11EdgeS001G032082F00LogY := by
  have hBridge1 : q11EdgeS001G032082F00LogDown = N3.frac (1156887901461) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1156887901461 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (57376273685 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G032082F00LogDown - (1 : Rat)) = N3.frac (57376273685) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1156887901461 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2256399529237 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G032082F00LogDown + (1 : Rat)) = N3.frac (2256399529237) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57376273685 : Int) * 1099511627776 * (2256399529237 : Int) = (57376273685 : Int) * 1099511627776 * (2256399529237 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G032082F00LogDown - (1 : Rat)) / (q11EdgeS001G032082F00LogDown + (1 : Rat))) = N3.frac (57376273685) (2256399529237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G032082F00LogDown = ((q11EdgeS001G032082F00LogDown - (1 : Rat)) / (q11EdgeS001G032082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G032082F00LogDown = N3.frac (57376273685) (2256399529237) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G032082F00LogY = N3.frac (57376273685) (2256399529237) := rfl
  have hInt23 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57376273685 : Int) * 2256399529237 = (57376273685 : Int) * 2256399529237 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G032082F00LogDown = q11EdgeS001G032082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G032082F00LogH0 : Rat := ((338757430121420147702262322622754675740914126293086556526214884576129239044796955340968921608142098582007918973860509655305476 : Rat) / 338684404517839735453913996481138355691659427687117455500931181991396121957622825599015054604040833255880865885817183775483051)
def q11EdgeS001G032082F00LogH1 : Rat := ((22182499290478494873453003238146725598409238310846281635809048658615371392052088951654636063509457313 : Rat) / 66521678375360866438936355588808630399173021221979029204913581010521972536827341269746424081405269379)
def q11EdgeS001G032082F00LogH2 : Rat := ((13071692787061448680809506376917009863253252253748160693451789391353764077216 : Rat) / 65328276632263203138479682299778787559108920465932656668249564662103988440455)
def q11EdgeS001G032082F00LogH3 : Rat := ((366791807543784914523369001949283640291920689427977 : Rat) / 2566251382690465454365599764851828587956907289351539)
def q11EdgeS001G032082F00LogH4 : Rat := ((56034355521988291607136884 : Rat) / 504042544718554566562414731)
def q11EdgeS001G032082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082F00LogP1 : Rat := ((3292036781976023479225 : Rat) / 5091338835540955217802169)
def q11EdgeS001G032082F00LogP2 : Rat := ((10837506173883052347409200581448474006600625 : Rat) / 25921731138287529842076765301533622100574821104561)
def q11EdgeS001G032082F00LogP3 : Rat := ((35677468949315250402175232952316094052332926867577442627559515625 : Rat) / 131976316428814551794908449090462197089108930234207387208584979115361592809)
def q11EdgeS001G032082F00LogP4 : Rat := ((117451540068953276462038485165150952132779756744368370005163626104522667436068250390625 : Rat) / 671936145205665317565013692816248791910838598201808375807207888995171439765932740098448728095002721)
def q11EdgeS001G032082F00LogP5 : Rat := ((386654790006724923061926516697641894765020535997650621018303392476902305213720893691084061578941277822265625 : Rat) / 3421054591089290257110242388698367229208681087748661166676072545367637595531543692919343985899402356120008746321385694701849)
def q11EdgeS001G032082F00LogP6 : Rat := ((1272881790629353837470632654242269732491496456206277031352747757803307471239184126284358306349191839774260431224008151484619140625 : Rat) / 17417748098118585770048329167533724015718293959906852675148267557864536414234242049172707489251427580999573838235882676463592006251929117429520510481)
theorem q11EdgeS001G032082F00LogH6_exact : hsum (q11EdgeS001G032082F00LogY ^ 2) 6 0 = q11EdgeS001G032082F00LogH6 := by
  have hBridge1 : q11EdgeS001G032082F00LogY = N3.frac (57376273685) (2256399529237) := rfl
  have hInt2 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57376273685 : Int) * (57376273685 : Int) * (5091338835540955217802169 : Int) = (3292036781976023479225 : Int) * 2256399529237 * 2256399529237 := rfl
  have hBridge6 : (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) = N3.frac (3292036781976023479225) (5091338835540955217802169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F00LogY ^ 2) = (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) := pow_two q11EdgeS001G032082F00LogY
  have hBridge8 : (q11EdgeS001G032082F00LogY ^ 2) = N3.frac (3292036781976023479225) (5091338835540955217802169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G032082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G032082F00LogH5_exact : hsum (q11EdgeS001G032082F00LogY ^ 2) 5 1 = q11EdgeS001G032082F00LogH5 := by
  have hBridge1 : q11EdgeS001G032082F00LogY = N3.frac (57376273685) (2256399529237) := rfl
  have hInt2 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57376273685 : Int) * (57376273685 : Int) * (5091338835540955217802169 : Int) = (3292036781976023479225 : Int) * 2256399529237 * 2256399529237 := rfl
  have hBridge6 : (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) = N3.frac (3292036781976023479225) (5091338835540955217802169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F00LogY ^ 2) = (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) := pow_two q11EdgeS001G032082F00LogY
  have hBridge8 : (q11EdgeS001G032082F00LogY ^ 2) = N3.frac (3292036781976023479225) (5091338835540955217802169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3292036781976023479225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5091338835540955217802169 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G032082F00LogY ^ 2) * q11EdgeS001G032082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082F00LogY ^ 2) * q11EdgeS001G032082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082F00LogY ^ 2) * q11EdgeS001G032082F00LogH6)) = q11EdgeS001G032082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F00LogY ^ 2) 5 0 q11EdgeS001G032082F00LogH6 q11EdgeS001G032082F00LogH5 q11EdgeS001G032082F00LogH6_exact hBridge32
theorem q11EdgeS001G032082F00LogH4_exact : hsum (q11EdgeS001G032082F00LogY ^ 2) 4 2 = q11EdgeS001G032082F00LogH4 := by
  have hBridge1 : q11EdgeS001G032082F00LogY = N3.frac (57376273685) (2256399529237) := rfl
  have hInt2 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57376273685 : Int) * (57376273685 : Int) * (5091338835540955217802169 : Int) = (3292036781976023479225 : Int) * 2256399529237 * 2256399529237 := rfl
  have hBridge6 : (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) = N3.frac (3292036781976023479225) (5091338835540955217802169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F00LogY ^ 2) = (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) := pow_two q11EdgeS001G032082F00LogY
  have hBridge8 : (q11EdgeS001G032082F00LogY ^ 2) = N3.frac (3292036781976023479225) (5091338835540955217802169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F00LogH4 = N3.frac (56034355521988291607136884) (504042544718554566562414731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56004727190950507395823859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3292036781976023479225 : Int) * (1 : Int) * (56004727190950507395823859 : Int) = (3292036781976023479225 : Int) * 5091338835540955217802169 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G032082F00LogY ^ 2) * q11EdgeS001G032082F00LogH5) = N3.frac (3292036781976023479225) (56004727190950507395823859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56004727190950507395823859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (504042544718554566562414731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56004727190950507395823859 + (3292036781976023479225 : Int) * 9) * (504042544718554566562414731 : Int) = (56034355521988291607136884 : Int) * 9 * 56004727190950507395823859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082F00LogY ^ 2) * q11EdgeS001G032082F00LogH5)) = N3.frac (56034355521988291607136884) (504042544718554566562414731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (504042544718554566562414731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (504042544718554566562414731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56034355521988291607136884 : Int) * 504042544718554566562414731 = (56034355521988291607136884 : Int) * 504042544718554566562414731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082F00LogY ^ 2) * q11EdgeS001G032082F00LogH5)) = q11EdgeS001G032082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F00LogY ^ 2) 4 1 q11EdgeS001G032082F00LogH5 q11EdgeS001G032082F00LogH4 q11EdgeS001G032082F00LogH5_exact hBridge32
theorem q11EdgeS001G032082F00LogH3_exact : hsum (q11EdgeS001G032082F00LogY ^ 2) 3 3 = q11EdgeS001G032082F00LogH3 := by
  have hBridge1 : q11EdgeS001G032082F00LogY = N3.frac (57376273685) (2256399529237) := rfl
  have hInt2 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57376273685 : Int) * (57376273685 : Int) * (5091338835540955217802169 : Int) = (3292036781976023479225 : Int) * 2256399529237 * 2256399529237 := rfl
  have hBridge6 : (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) = N3.frac (3292036781976023479225) (5091338835540955217802169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F00LogY ^ 2) = (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) := pow_two q11EdgeS001G032082F00LogY
  have hBridge8 : (q11EdgeS001G032082F00LogY ^ 2) = N3.frac (3292036781976023479225) (5091338835540955217802169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F00LogH3 = N3.frac (366791807543784914523369001949283640291920689427977) (2566251382690465454365599764851828587956907289351539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F00LogH4 = N3.frac (56034355521988291607136884) (504042544718554566562414731) := rfl
  have hInt19 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (504042544718554566562414731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2566251382690465454365599764851828587956907289351539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3292036781976023479225 : Int) * (56034355521988291607136884 : Int) * (2566251382690465454365599764851828587956907289351539 : Int) = (184467159432706756854749827593842012362505234900 : Int) * 5091338835540955217802169 * 504042544718554566562414731 := rfl
  have hBridge23 : ((q11EdgeS001G032082F00LogY ^ 2) * q11EdgeS001G032082F00LogH4) = N3.frac (184467159432706756854749827593842012362505234900) (2566251382690465454365599764851828587956907289351539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2566251382690465454365599764851828587956907289351539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2566251382690465454365599764851828587956907289351539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2566251382690465454365599764851828587956907289351539 + (184467159432706756854749827593842012362505234900 : Int) * 7) * (2566251382690465454365599764851828587956907289351539 : Int) = (366791807543784914523369001949283640291920689427977 : Int) * 7 * 2566251382690465454365599764851828587956907289351539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082F00LogY ^ 2) * q11EdgeS001G032082F00LogH4)) = N3.frac (366791807543784914523369001949283640291920689427977) (2566251382690465454365599764851828587956907289351539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2566251382690465454365599764851828587956907289351539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2566251382690465454365599764851828587956907289351539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (366791807543784914523369001949283640291920689427977 : Int) * 2566251382690465454365599764851828587956907289351539 = (366791807543784914523369001949283640291920689427977 : Int) * 2566251382690465454365599764851828587956907289351539 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082F00LogY ^ 2) * q11EdgeS001G032082F00LogH4)) = q11EdgeS001G032082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F00LogY ^ 2) 3 2 q11EdgeS001G032082F00LogH4 q11EdgeS001G032082F00LogH3 q11EdgeS001G032082F00LogH4_exact hBridge32
theorem q11EdgeS001G032082F00LogH2_exact : hsum (q11EdgeS001G032082F00LogY ^ 2) 2 4 = q11EdgeS001G032082F00LogH2 := by
  have hBridge1 : q11EdgeS001G032082F00LogY = N3.frac (57376273685) (2256399529237) := rfl
  have hInt2 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57376273685 : Int) * (57376273685 : Int) * (5091338835540955217802169 : Int) = (3292036781976023479225 : Int) * 2256399529237 * 2256399529237 := rfl
  have hBridge6 : (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) = N3.frac (3292036781976023479225) (5091338835540955217802169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F00LogY ^ 2) = (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) := pow_two q11EdgeS001G032082F00LogY
  have hBridge8 : (q11EdgeS001G032082F00LogY ^ 2) = N3.frac (3292036781976023479225) (5091338835540955217802169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F00LogH2 = N3.frac (13071692787061448680809506376917009863253252253748160693451789391353764077216) (65328276632263203138479682299778787559108920465932656668249564662103988440455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F00LogH3 = N3.frac (366791807543784914523369001949283640291920689427977) (2566251382690465454365599764851828587956907289351539) := rfl
  have hInt19 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2566251382690465454365599764851828587956907289351539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13065655326452640627695936459955757511821784093186531333649912932420797688091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3292036781976023479225 : Int) * (366791807543784914523369001949283640291920689427977 : Int) * (13065655326452640627695936459955757511821784093186531333649912932420797688091 : Int) = (1207492121761610622713983392250470286293632112325871960375291786593277825 : Int) * 5091338835540955217802169 * 2566251382690465454365599764851828587956907289351539 := rfl
  have hBridge23 : ((q11EdgeS001G032082F00LogY ^ 2) * q11EdgeS001G032082F00LogH3) = N3.frac (1207492121761610622713983392250470286293632112325871960375291786593277825) (13065655326452640627695936459955757511821784093186531333649912932420797688091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13065655326452640627695936459955757511821784093186531333649912932420797688091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65328276632263203138479682299778787559108920465932656668249564662103988440455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13065655326452640627695936459955757511821784093186531333649912932420797688091 + (1207492121761610622713983392250470286293632112325871960375291786593277825 : Int) * 5) * (65328276632263203138479682299778787559108920465932656668249564662103988440455 : Int) = (13071692787061448680809506376917009863253252253748160693451789391353764077216 : Int) * 5 * 13065655326452640627695936459955757511821784093186531333649912932420797688091 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082F00LogY ^ 2) * q11EdgeS001G032082F00LogH3)) = N3.frac (13071692787061448680809506376917009863253252253748160693451789391353764077216) (65328276632263203138479682299778787559108920465932656668249564662103988440455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65328276632263203138479682299778787559108920465932656668249564662103988440455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65328276632263203138479682299778787559108920465932656668249564662103988440455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13071692787061448680809506376917009863253252253748160693451789391353764077216 : Int) * 65328276632263203138479682299778787559108920465932656668249564662103988440455 = (13071692787061448680809506376917009863253252253748160693451789391353764077216 : Int) * 65328276632263203138479682299778787559108920465932656668249564662103988440455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082F00LogY ^ 2) * q11EdgeS001G032082F00LogH3)) = q11EdgeS001G032082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F00LogY ^ 2) 2 3 q11EdgeS001G032082F00LogH3 q11EdgeS001G032082F00LogH2 q11EdgeS001G032082F00LogH3_exact hBridge32
theorem q11EdgeS001G032082F00LogH1_exact : hsum (q11EdgeS001G032082F00LogY ^ 2) 1 5 = q11EdgeS001G032082F00LogH1 := by
  have hBridge1 : q11EdgeS001G032082F00LogY = N3.frac (57376273685) (2256399529237) := rfl
  have hInt2 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57376273685 : Int) * (57376273685 : Int) * (5091338835540955217802169 : Int) = (3292036781976023479225 : Int) * 2256399529237 * 2256399529237 := rfl
  have hBridge6 : (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) = N3.frac (3292036781976023479225) (5091338835540955217802169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F00LogY ^ 2) = (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) := pow_two q11EdgeS001G032082F00LogY
  have hBridge8 : (q11EdgeS001G032082F00LogY ^ 2) = N3.frac (3292036781976023479225) (5091338835540955217802169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F00LogH1 = N3.frac (22182499290478494873453003238146725598409238310846281635809048658615371392052088951654636063509457313) (66521678375360866438936355588808630399173021221979029204913581010521972536827341269746424081405269379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F00LogH2 = N3.frac (13071692787061448680809506376917009863253252253748160693451789391353764077216) (65328276632263203138479682299778787559108920465932656668249564662103988440455) := rfl
  have hInt19 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65328276632263203138479682299778787559108920465932656668249564662103988440455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66521678375360866438936355588808630399173021221979029204913581010521972536827341269746424081405269379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3292036781976023479225 : Int) * (13071692787061448680809506376917009863253252253748160693451789391353764077216 : Int) * (66521678375360866438936355588808630399173021221979029204913581010521972536827341269746424081405269379 : Int) = (8606498691539393807551375210515465351564570186605234171188321774713879776308528405828036374367520 : Int) * 5091338835540955217802169 * 65328276632263203138479682299778787559108920465932656668249564662103988440455 := rfl
  have hBridge23 : ((q11EdgeS001G032082F00LogY ^ 2) * q11EdgeS001G032082F00LogH2) = N3.frac (8606498691539393807551375210515465351564570186605234171188321774713879776308528405828036374367520) (66521678375360866438936355588808630399173021221979029204913581010521972536827341269746424081405269379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66521678375360866438936355588808630399173021221979029204913581010521972536827341269746424081405269379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66521678375360866438936355588808630399173021221979029204913581010521972536827341269746424081405269379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66521678375360866438936355588808630399173021221979029204913581010521972536827341269746424081405269379 + (8606498691539393807551375210515465351564570186605234171188321774713879776308528405828036374367520 : Int) * 3) * (66521678375360866438936355588808630399173021221979029204913581010521972536827341269746424081405269379 : Int) = (22182499290478494873453003238146725598409238310846281635809048658615371392052088951654636063509457313 : Int) * 3 * 66521678375360866438936355588808630399173021221979029204913581010521972536827341269746424081405269379 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082F00LogY ^ 2) * q11EdgeS001G032082F00LogH2)) = N3.frac (22182499290478494873453003238146725598409238310846281635809048658615371392052088951654636063509457313) (66521678375360866438936355588808630399173021221979029204913581010521972536827341269746424081405269379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66521678375360866438936355588808630399173021221979029204913581010521972536827341269746424081405269379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66521678375360866438936355588808630399173021221979029204913581010521972536827341269746424081405269379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22182499290478494873453003238146725598409238310846281635809048658615371392052088951654636063509457313 : Int) * 66521678375360866438936355588808630399173021221979029204913581010521972536827341269746424081405269379 = (22182499290478494873453003238146725598409238310846281635809048658615371392052088951654636063509457313 : Int) * 66521678375360866438936355588808630399173021221979029204913581010521972536827341269746424081405269379 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082F00LogY ^ 2) * q11EdgeS001G032082F00LogH2)) = q11EdgeS001G032082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F00LogY ^ 2) 1 4 q11EdgeS001G032082F00LogH2 q11EdgeS001G032082F00LogH1 q11EdgeS001G032082F00LogH2_exact hBridge32
theorem q11EdgeS001G032082F00LogH0_exact : hsum (q11EdgeS001G032082F00LogY ^ 2) 0 6 = q11EdgeS001G032082F00LogH0 := by
  have hBridge1 : q11EdgeS001G032082F00LogY = N3.frac (57376273685) (2256399529237) := rfl
  have hInt2 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57376273685 : Int) * (57376273685 : Int) * (5091338835540955217802169 : Int) = (3292036781976023479225 : Int) * 2256399529237 * 2256399529237 := rfl
  have hBridge6 : (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) = N3.frac (3292036781976023479225) (5091338835540955217802169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F00LogY ^ 2) = (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) := pow_two q11EdgeS001G032082F00LogY
  have hBridge8 : (q11EdgeS001G032082F00LogY ^ 2) = N3.frac (3292036781976023479225) (5091338835540955217802169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F00LogH0 = N3.frac (338757430121420147702262322622754675740914126293086556526214884576129239044796955340968921608142098582007918973860509655305476) (338684404517839735453913996481138355691659427687117455500931181991396121957622825599015054604040833255880865885817183775483051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F00LogH1 = N3.frac (22182499290478494873453003238146725598409238310846281635809048658615371392052088951654636063509457313) (66521678375360866438936355588808630399173021221979029204913581010521972536827341269746424081405269379) := rfl
  have hInt19 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66521678375360866438936355588808630399173021221979029204913581010521972536827341269746424081405269379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (338684404517839735453913996481138355691659427687117455500931181991396121957622825599015054604040833255880865885817183775483051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3292036781976023479225 : Int) * (22182499290478494873453003238146725598409238310846281635809048658615371392052088951654636063509457313 : Int) * (338684404517839735453913996481138355691659427687117455500931181991396121957622825599015054604040833255880865885817183775483051 : Int) = (73025603580412248348326141616320049254698605969101025283702584733117087174129741953867004101265326127053088043325879822425 : Int) * 5091338835540955217802169 * 66521678375360866438936355588808630399173021221979029204913581010521972536827341269746424081405269379 := rfl
  have hBridge23 : ((q11EdgeS001G032082F00LogY ^ 2) * q11EdgeS001G032082F00LogH1) = N3.frac (73025603580412248348326141616320049254698605969101025283702584733117087174129741953867004101265326127053088043325879822425) (338684404517839735453913996481138355691659427687117455500931181991396121957622825599015054604040833255880865885817183775483051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (338684404517839735453913996481138355691659427687117455500931181991396121957622825599015054604040833255880865885817183775483051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (338684404517839735453913996481138355691659427687117455500931181991396121957622825599015054604040833255880865885817183775483051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 338684404517839735453913996481138355691659427687117455500931181991396121957622825599015054604040833255880865885817183775483051 + (73025603580412248348326141616320049254698605969101025283702584733117087174129741953867004101265326127053088043325879822425 : Int) * 1) * (338684404517839735453913996481138355691659427687117455500931181991396121957622825599015054604040833255880865885817183775483051 : Int) = (338757430121420147702262322622754675740914126293086556526214884576129239044796955340968921608142098582007918973860509655305476 : Int) * 1 * 338684404517839735453913996481138355691659427687117455500931181991396121957622825599015054604040833255880865885817183775483051 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082F00LogY ^ 2) * q11EdgeS001G032082F00LogH1)) = N3.frac (338757430121420147702262322622754675740914126293086556526214884576129239044796955340968921608142098582007918973860509655305476) (338684404517839735453913996481138355691659427687117455500931181991396121957622825599015054604040833255880865885817183775483051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (338684404517839735453913996481138355691659427687117455500931181991396121957622825599015054604040833255880865885817183775483051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (338684404517839735453913996481138355691659427687117455500931181991396121957622825599015054604040833255880865885817183775483051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (338757430121420147702262322622754675740914126293086556526214884576129239044796955340968921608142098582007918973860509655305476 : Int) * 338684404517839735453913996481138355691659427687117455500931181991396121957622825599015054604040833255880865885817183775483051 = (338757430121420147702262322622754675740914126293086556526214884576129239044796955340968921608142098582007918973860509655305476 : Int) * 338684404517839735453913996481138355691659427687117455500931181991396121957622825599015054604040833255880865885817183775483051 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082F00LogY ^ 2) * q11EdgeS001G032082F00LogH1)) = q11EdgeS001G032082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F00LogY ^ 2) 0 5 q11EdgeS001G032082F00LogH1 q11EdgeS001G032082F00LogH0 q11EdgeS001G032082F00LogH1_exact hBridge32
theorem q11EdgeS001G032082F00LogP0_exact : (q11EdgeS001G032082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G032082F00LogP0 := by
  have hBridge1 : q11EdgeS001G032082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G032082F00LogP1_exact : (q11EdgeS001G032082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G032082F00LogP1 := by
  have hBridge1 : q11EdgeS001G032082F00LogP1 = N3.frac (3292036781976023479225) (5091338835540955217802169) := rfl
  have hBridge2 : q11EdgeS001G032082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082F00LogY = N3.frac (57376273685) (2256399529237) := rfl
  have hInt4 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57376273685 : Int) * (57376273685 : Int) * (5091338835540955217802169 : Int) = (3292036781976023479225 : Int) * 2256399529237 * 2256399529237 := rfl
  have hBridge8 : (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) = N3.frac (3292036781976023479225) (5091338835540955217802169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F00LogY ^ 2) = (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) := pow_two q11EdgeS001G032082F00LogY
  have hBridge10 : (q11EdgeS001G032082F00LogY ^ 2) = N3.frac (3292036781976023479225) (5091338835540955217802169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3292036781976023479225 : Int) * (5091338835540955217802169 : Int) = (3292036781976023479225 : Int) * 1 * 5091338835540955217802169 := rfl
  have hBridge15 : (q11EdgeS001G032082F00LogP0 * (q11EdgeS001G032082F00LogY ^ 2)) = N3.frac (3292036781976023479225) (5091338835540955217802169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3292036781976023479225 : Int) * 5091338835540955217802169 = (3292036781976023479225 : Int) * 5091338835540955217802169 := rfl
  have hBridge19 : (q11EdgeS001G032082F00LogP0 * (q11EdgeS001G032082F00LogY ^ 2)) = q11EdgeS001G032082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F00LogY ^ 2) 0 q11EdgeS001G032082F00LogP0 q11EdgeS001G032082F00LogP1 q11EdgeS001G032082F00LogP0_exact hBridge19
theorem q11EdgeS001G032082F00LogP2_exact : (q11EdgeS001G032082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G032082F00LogP2 := by
  have hBridge1 : q11EdgeS001G032082F00LogP2 = N3.frac (10837506173883052347409200581448474006600625) (25921731138287529842076765301533622100574821104561) := rfl
  have hBridge2 : q11EdgeS001G032082F00LogP1 = N3.frac (3292036781976023479225) (5091338835540955217802169) := rfl
  have hBridge3 : q11EdgeS001G032082F00LogY = N3.frac (57376273685) (2256399529237) := rfl
  have hInt4 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57376273685 : Int) * (57376273685 : Int) * (5091338835540955217802169 : Int) = (3292036781976023479225 : Int) * 2256399529237 * 2256399529237 := rfl
  have hBridge8 : (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) = N3.frac (3292036781976023479225) (5091338835540955217802169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F00LogY ^ 2) = (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) := pow_two q11EdgeS001G032082F00LogY
  have hBridge10 : (q11EdgeS001G032082F00LogY ^ 2) = N3.frac (3292036781976023479225) (5091338835540955217802169) := hBridge9.trans hBridge8
  have hInt11 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25921731138287529842076765301533622100574821104561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3292036781976023479225 : Int) * (3292036781976023479225 : Int) * (25921731138287529842076765301533622100574821104561 : Int) = (10837506173883052347409200581448474006600625 : Int) * 5091338835540955217802169 * 5091338835540955217802169 := rfl
  have hBridge15 : (q11EdgeS001G032082F00LogP1 * (q11EdgeS001G032082F00LogY ^ 2)) = N3.frac (10837506173883052347409200581448474006600625) (25921731138287529842076765301533622100574821104561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25921731138287529842076765301533622100574821104561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25921731138287529842076765301533622100574821104561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10837506173883052347409200581448474006600625 : Int) * 25921731138287529842076765301533622100574821104561 = (10837506173883052347409200581448474006600625 : Int) * 25921731138287529842076765301533622100574821104561 := rfl
  have hBridge19 : (q11EdgeS001G032082F00LogP1 * (q11EdgeS001G032082F00LogY ^ 2)) = q11EdgeS001G032082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F00LogY ^ 2) 1 q11EdgeS001G032082F00LogP1 q11EdgeS001G032082F00LogP2 q11EdgeS001G032082F00LogP1_exact hBridge19
theorem q11EdgeS001G032082F00LogP3_exact : (q11EdgeS001G032082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G032082F00LogP3 := by
  have hBridge1 : q11EdgeS001G032082F00LogP3 = N3.frac (35677468949315250402175232952316094052332926867577442627559515625) (131976316428814551794908449090462197089108930234207387208584979115361592809) := rfl
  have hBridge2 : q11EdgeS001G032082F00LogP2 = N3.frac (10837506173883052347409200581448474006600625) (25921731138287529842076765301533622100574821104561) := rfl
  have hBridge3 : q11EdgeS001G032082F00LogY = N3.frac (57376273685) (2256399529237) := rfl
  have hInt4 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57376273685 : Int) * (57376273685 : Int) * (5091338835540955217802169 : Int) = (3292036781976023479225 : Int) * 2256399529237 * 2256399529237 := rfl
  have hBridge8 : (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) = N3.frac (3292036781976023479225) (5091338835540955217802169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F00LogY ^ 2) = (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) := pow_two q11EdgeS001G032082F00LogY
  have hBridge10 : (q11EdgeS001G032082F00LogY ^ 2) = N3.frac (3292036781976023479225) (5091338835540955217802169) := hBridge9.trans hBridge8
  have hInt11 : (25921731138287529842076765301533622100574821104561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (131976316428814551794908449090462197089108930234207387208584979115361592809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10837506173883052347409200581448474006600625 : Int) * (3292036781976023479225 : Int) * (131976316428814551794908449090462197089108930234207387208584979115361592809 : Int) = (35677468949315250402175232952316094052332926867577442627559515625 : Int) * 25921731138287529842076765301533622100574821104561 * 5091338835540955217802169 := rfl
  have hBridge15 : (q11EdgeS001G032082F00LogP2 * (q11EdgeS001G032082F00LogY ^ 2)) = N3.frac (35677468949315250402175232952316094052332926867577442627559515625) (131976316428814551794908449090462197089108930234207387208584979115361592809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131976316428814551794908449090462197089108930234207387208584979115361592809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (131976316428814551794908449090462197089108930234207387208584979115361592809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35677468949315250402175232952316094052332926867577442627559515625 : Int) * 131976316428814551794908449090462197089108930234207387208584979115361592809 = (35677468949315250402175232952316094052332926867577442627559515625 : Int) * 131976316428814551794908449090462197089108930234207387208584979115361592809 := rfl
  have hBridge19 : (q11EdgeS001G032082F00LogP2 * (q11EdgeS001G032082F00LogY ^ 2)) = q11EdgeS001G032082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F00LogY ^ 2) 2 q11EdgeS001G032082F00LogP2 q11EdgeS001G032082F00LogP3 q11EdgeS001G032082F00LogP2_exact hBridge19
theorem q11EdgeS001G032082F00LogP4_exact : (q11EdgeS001G032082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G032082F00LogP4 := by
  have hBridge1 : q11EdgeS001G032082F00LogP4 = N3.frac (117451540068953276462038485165150952132779756744368370005163626104522667436068250390625) (671936145205665317565013692816248791910838598201808375807207888995171439765932740098448728095002721) := rfl
  have hBridge2 : q11EdgeS001G032082F00LogP3 = N3.frac (35677468949315250402175232952316094052332926867577442627559515625) (131976316428814551794908449090462197089108930234207387208584979115361592809) := rfl
  have hBridge3 : q11EdgeS001G032082F00LogY = N3.frac (57376273685) (2256399529237) := rfl
  have hInt4 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57376273685 : Int) * (57376273685 : Int) * (5091338835540955217802169 : Int) = (3292036781976023479225 : Int) * 2256399529237 * 2256399529237 := rfl
  have hBridge8 : (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) = N3.frac (3292036781976023479225) (5091338835540955217802169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F00LogY ^ 2) = (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) := pow_two q11EdgeS001G032082F00LogY
  have hBridge10 : (q11EdgeS001G032082F00LogY ^ 2) = N3.frac (3292036781976023479225) (5091338835540955217802169) := hBridge9.trans hBridge8
  have hInt11 : (131976316428814551794908449090462197089108930234207387208584979115361592809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (671936145205665317565013692816248791910838598201808375807207888995171439765932740098448728095002721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35677468949315250402175232952316094052332926867577442627559515625 : Int) * (3292036781976023479225 : Int) * (671936145205665317565013692816248791910838598201808375807207888995171439765932740098448728095002721 : Int) = (117451540068953276462038485165150952132779756744368370005163626104522667436068250390625 : Int) * 131976316428814551794908449090462197089108930234207387208584979115361592809 * 5091338835540955217802169 := rfl
  have hBridge15 : (q11EdgeS001G032082F00LogP3 * (q11EdgeS001G032082F00LogY ^ 2)) = N3.frac (117451540068953276462038485165150952132779756744368370005163626104522667436068250390625) (671936145205665317565013692816248791910838598201808375807207888995171439765932740098448728095002721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (671936145205665317565013692816248791910838598201808375807207888995171439765932740098448728095002721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (671936145205665317565013692816248791910838598201808375807207888995171439765932740098448728095002721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (117451540068953276462038485165150952132779756744368370005163626104522667436068250390625 : Int) * 671936145205665317565013692816248791910838598201808375807207888995171439765932740098448728095002721 = (117451540068953276462038485165150952132779756744368370005163626104522667436068250390625 : Int) * 671936145205665317565013692816248791910838598201808375807207888995171439765932740098448728095002721 := rfl
  have hBridge19 : (q11EdgeS001G032082F00LogP3 * (q11EdgeS001G032082F00LogY ^ 2)) = q11EdgeS001G032082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F00LogY ^ 2) 3 q11EdgeS001G032082F00LogP3 q11EdgeS001G032082F00LogP4 q11EdgeS001G032082F00LogP3_exact hBridge19
theorem q11EdgeS001G032082F00LogP5_exact : (q11EdgeS001G032082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G032082F00LogP5 := by
  have hBridge1 : q11EdgeS001G032082F00LogP5 = N3.frac (386654790006724923061926516697641894765020535997650621018303392476902305213720893691084061578941277822265625) (3421054591089290257110242388698367229208681087748661166676072545367637595531543692919343985899402356120008746321385694701849) := rfl
  have hBridge2 : q11EdgeS001G032082F00LogP4 = N3.frac (117451540068953276462038485165150952132779756744368370005163626104522667436068250390625) (671936145205665317565013692816248791910838598201808375807207888995171439765932740098448728095002721) := rfl
  have hBridge3 : q11EdgeS001G032082F00LogY = N3.frac (57376273685) (2256399529237) := rfl
  have hInt4 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57376273685 : Int) * (57376273685 : Int) * (5091338835540955217802169 : Int) = (3292036781976023479225 : Int) * 2256399529237 * 2256399529237 := rfl
  have hBridge8 : (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) = N3.frac (3292036781976023479225) (5091338835540955217802169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F00LogY ^ 2) = (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) := pow_two q11EdgeS001G032082F00LogY
  have hBridge10 : (q11EdgeS001G032082F00LogY ^ 2) = N3.frac (3292036781976023479225) (5091338835540955217802169) := hBridge9.trans hBridge8
  have hInt11 : (671936145205665317565013692816248791910838598201808375807207888995171439765932740098448728095002721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3421054591089290257110242388698367229208681087748661166676072545367637595531543692919343985899402356120008746321385694701849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117451540068953276462038485165150952132779756744368370005163626104522667436068250390625 : Int) * (3292036781976023479225 : Int) * (3421054591089290257110242388698367229208681087748661166676072545367637595531543692919343985899402356120008746321385694701849 : Int) = (386654790006724923061926516697641894765020535997650621018303392476902305213720893691084061578941277822265625 : Int) * 671936145205665317565013692816248791910838598201808375807207888995171439765932740098448728095002721 * 5091338835540955217802169 := rfl
  have hBridge15 : (q11EdgeS001G032082F00LogP4 * (q11EdgeS001G032082F00LogY ^ 2)) = N3.frac (386654790006724923061926516697641894765020535997650621018303392476902305213720893691084061578941277822265625) (3421054591089290257110242388698367229208681087748661166676072545367637595531543692919343985899402356120008746321385694701849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3421054591089290257110242388698367229208681087748661166676072545367637595531543692919343985899402356120008746321385694701849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3421054591089290257110242388698367229208681087748661166676072545367637595531543692919343985899402356120008746321385694701849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (386654790006724923061926516697641894765020535997650621018303392476902305213720893691084061578941277822265625 : Int) * 3421054591089290257110242388698367229208681087748661166676072545367637595531543692919343985899402356120008746321385694701849 = (386654790006724923061926516697641894765020535997650621018303392476902305213720893691084061578941277822265625 : Int) * 3421054591089290257110242388698367229208681087748661166676072545367637595531543692919343985899402356120008746321385694701849 := rfl
  have hBridge19 : (q11EdgeS001G032082F00LogP4 * (q11EdgeS001G032082F00LogY ^ 2)) = q11EdgeS001G032082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F00LogY ^ 2) 4 q11EdgeS001G032082F00LogP4 q11EdgeS001G032082F00LogP5 q11EdgeS001G032082F00LogP4_exact hBridge19
theorem q11EdgeS001G032082F00LogP6_exact : (q11EdgeS001G032082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G032082F00LogP6 := by
  have hBridge1 : q11EdgeS001G032082F00LogP6 = N3.frac (1272881790629353837470632654242269732491496456206277031352747757803307471239184126284358306349191839774260431224008151484619140625) (17417748098118585770048329167533724015718293959906852675148267557864536414234242049172707489251427580999573838235882676463592006251929117429520510481) := rfl
  have hBridge2 : q11EdgeS001G032082F00LogP5 = N3.frac (386654790006724923061926516697641894765020535997650621018303392476902305213720893691084061578941277822265625) (3421054591089290257110242388698367229208681087748661166676072545367637595531543692919343985899402356120008746321385694701849) := rfl
  have hBridge3 : q11EdgeS001G032082F00LogY = N3.frac (57376273685) (2256399529237) := rfl
  have hInt4 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57376273685 : Int) * (57376273685 : Int) * (5091338835540955217802169 : Int) = (3292036781976023479225 : Int) * 2256399529237 * 2256399529237 := rfl
  have hBridge8 : (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) = N3.frac (3292036781976023479225) (5091338835540955217802169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F00LogY ^ 2) = (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) := pow_two q11EdgeS001G032082F00LogY
  have hBridge10 : (q11EdgeS001G032082F00LogY ^ 2) = N3.frac (3292036781976023479225) (5091338835540955217802169) := hBridge9.trans hBridge8
  have hInt11 : (3421054591089290257110242388698367229208681087748661166676072545367637595531543692919343985899402356120008746321385694701849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17417748098118585770048329167533724015718293959906852675148267557864536414234242049172707489251427580999573838235882676463592006251929117429520510481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (386654790006724923061926516697641894765020535997650621018303392476902305213720893691084061578941277822265625 : Int) * (3292036781976023479225 : Int) * (17417748098118585770048329167533724015718293959906852675148267557864536414234242049172707489251427580999573838235882676463592006251929117429520510481 : Int) = (1272881790629353837470632654242269732491496456206277031352747757803307471239184126284358306349191839774260431224008151484619140625 : Int) * 3421054591089290257110242388698367229208681087748661166676072545367637595531543692919343985899402356120008746321385694701849 * 5091338835540955217802169 := rfl
  have hBridge15 : (q11EdgeS001G032082F00LogP5 * (q11EdgeS001G032082F00LogY ^ 2)) = N3.frac (1272881790629353837470632654242269732491496456206277031352747757803307471239184126284358306349191839774260431224008151484619140625) (17417748098118585770048329167533724015718293959906852675148267557864536414234242049172707489251427580999573838235882676463592006251929117429520510481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17417748098118585770048329167533724015718293959906852675148267557864536414234242049172707489251427580999573838235882676463592006251929117429520510481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17417748098118585770048329167533724015718293959906852675148267557864536414234242049172707489251427580999573838235882676463592006251929117429520510481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1272881790629353837470632654242269732491496456206277031352747757803307471239184126284358306349191839774260431224008151484619140625 : Int) * 17417748098118585770048329167533724015718293959906852675148267557864536414234242049172707489251427580999573838235882676463592006251929117429520510481 = (1272881790629353837470632654242269732491496456206277031352747757803307471239184126284358306349191839774260431224008151484619140625 : Int) * 17417748098118585770048329167533724015718293959906852675148267557864536414234242049172707489251427580999573838235882676463592006251929117429520510481 := rfl
  have hBridge19 : (q11EdgeS001G032082F00LogP5 * (q11EdgeS001G032082F00LogY ^ 2)) = q11EdgeS001G032082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F00LogY ^ 2) 5 q11EdgeS001G032082F00LogP5 q11EdgeS001G032082F00LogP6 q11EdgeS001G032082F00LogP5_exact hBridge19
def q11EdgeS001G032082F00LogPositive : QI := ⟨((1171149753447 : Rat) / 549755813888), ((146393719181 : Rat) / 68719476736)⟩
theorem q11EdgeS001G032082F00LogPositive_exact : logPos q11EdgeS001G032082F00LogArgument q11EdgeS001G032082F00LogK = q11EdgeS001G032082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G032082F00LogArgument q11EdgeS001G032082F00LogK q11EdgeS001G032082F00LogDown q11EdgeS001G032082F00LogUp q11EdgeS001G032082F00LogY q11EdgeS001G032082F00LogH0 q11EdgeS001G032082F00LogP6 q11EdgeS001G032082F00LogPositive
    q11EdgeS001G032082F00LogDown_exact q11EdgeS001G032082F00LogUp_exact q11EdgeS001G032082F00LogY_exact q11EdgeS001G032082F00LogH0_exact q11EdgeS001G032082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F00LogDown = N3.frac (1156887901461) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G032082F00LogUp = N3.frac (578443950731) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G032082F00LogY = N3.frac (57376273685) (2256399529237) := rfl
  have hBridge7 : q11EdgeS001G032082F00LogH0 = N3.frac (338757430121420147702262322622754675740914126293086556526214884576129239044796955340968921608142098582007918973860509655305476) (338684404517839735453913996481138355691659427687117455500931181991396121957622825599015054604040833255880865885817183775483051) := rfl
  have hBridge8 : q11EdgeS001G032082F00LogP6 = N3.frac (1272881790629353837470632654242269732491496456206277031352747757803307471239184126284358306349191839774260431224008151484619140625) (17417748098118585770048329167533724015718293959906852675148267557864536414234242049172707489251427580999573838235882676463592006251929117429520510481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1156887901461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1156887901460 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G032082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2256399529237 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2256399529236 rfl
  have hInt15 : (0 : Int) * 2256399529237 ≤ (57376273685 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57376273685 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G032082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (338684404517839735453913996481138355691659427687117455500931181991396121957622825599015054604040833255880865885817183775483051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (764207330913967255046424160169125860332524592160544670321826415060520181769567582545223321739433585596494799746513826466045070578672462087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57376273685 : Int) * (338757430121420147702262322622754675740914126293086556526214884576129239044796955340968921608142098582007918973860509655305476 : Int) * (764207330913967255046424160169125860332524592160544670321826415060520181769567582545223321739433585596494799746513826466045070578672462087 : Int) = (19436639023473865175438126916466939283924119062274788790642328094560676437365058084898155339268071372611536775881524962996392003255199060 : Int) * 2256399529237 * 338684404517839735453913996481138355691659427687117455500931181991396121957622825599015054604040833255880865885817183775483051 := rfl
  have hBridge21 : (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogH0) = N3.frac (19436639023473865175438126916466939283924119062274788790642328094560676437365058084898155339268071372611536775881524962996392003255199060) (764207330913967255046424160169125860332524592160544670321826415060520181769567582545223321739433585596494799746513826466045070578672462087) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (764207330913967255046424160169125860332524592160544670321826415060520181769567582545223321739433585596494799746513826466045070578672462087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (764207330913967255046424160169125860332524592160544670321826415060520181769567582545223321739433585596494799746513826466045070578672462087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (19436639023473865175438126916466939283924119062274788790642328094560676437365058084898155339268071372611536775881524962996392003255199060 : Int) * (764207330913967255046424160169125860332524592160544670321826415060520181769567582545223321739433585596494799746513826466045070578672462087 : Int) = (38873278046947730350876253832933878567848238124549577581284656189121352874730116169796310678536142745223073551763049925992784006510398120 : Int) * 1 * 764207330913967255046424160169125860332524592160544670321826415060520181769567582545223321739433585596494799746513826466045070578672462087 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogH0)) = N3.frac (38873278046947730350876253832933878567848238124549577581284656189121352874730116169796310678536142745223073551763049925992784006510398120) (764207330913967255046424160169125860332524592160544670321826415060520181769567582545223321739433585596494799746513826466045070578672462087) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17417748098118585770048329167533724015718293959906852675148267557864536414234242049172707489251427580999573838235882676463592006251929117429520510481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39301398608963429016937257068361510973388239679542602928574865006741659622095387785598807384055625431297636094493066861733612582876889221391062971375964324432997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57376273685 : Int) * (1272881790629353837470632654242269732491496456206277031352747757803307471239184126284358306349191839774260431224008151484619140625 : Int) * (39301398608963429016937257068361510973388239679542602928574865006741659622095387785598807384055625431297636094493066861733612582876889221391062971375964324432997 : Int) = (73033213987802674173420027319902444467023837606498967765824581128492663868024694525798944319694304177456635120374811242252446880489501953125 : Int) * 2256399529237 * 17417748098118585770048329167533724015718293959906852675148267557864536414234242049172707489251427580999573838235882676463592006251929117429520510481 := rfl
  have hBridge31 : (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogP6) = N3.frac (73033213987802674173420027319902444467023837606498967765824581128492663868024694525798944319694304177456635120374811242252446880489501953125) (39301398608963429016937257068361510973388239679542602928574865006741659622095387785598807384055625431297636094493066861733612582876889221391062971375964324432997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2256399529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57376273685 : Int) * (57376273685 : Int) * (5091338835540955217802169 : Int) = (3292036781976023479225 : Int) * 2256399529237 * 2256399529237 := rfl
  have hBridge36 : (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) = N3.frac (3292036781976023479225) (5091338835540955217802169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G032082F00LogY ^ 2) = (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogY) := pow_two q11EdgeS001G032082F00LogY
  have hBridge38 : (q11EdgeS001G032082F00LogY ^ 2) = N3.frac (3292036781976023479225) (5091338835540955217802169) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5091338835540955217802169 - (3292036781976023479225 : Int) * 1) * (5091338835540955217802169 : Int) = (5088046798758979194322944 : Int) * 1 * 5091338835540955217802169 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G032082F00LogY ^ 2)) = N3.frac (5088046798758979194322944) (5091338835540955217802169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39301398608963429016937257068361510973388239679542602928574865006741659622095387785598807384055625431297636094493066861733612582876889221391062971375964324432997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5091338835540955217802169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39275986501464191614430081942935026818231307268081913944942931869020698567575568593730593328094365092820069364669476349666294565776680252750112581451975934083072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5088046798758979194322944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (73033213987802674173420027319902444467023837606498967765824581128492663868024694525798944319694304177456635120374811242252446880489501953125 : Int) * 5091338835540955217802169 * (39275986501464191614430081942935026818231307268081913944942931869020698567575568593730593328094365092820069364669476349666294565776680252750112581451975934083072 : Int) = (73033213987802674173420027319902444467023837606498967765824581128492663868024694525798944319694304177456635120374811242252446880489501953125 : Int) * 39301398608963429016937257068361510973388239679542602928574865006741659622095387785598807384055625431297636094493066861733612582876889221391062971375964324432997 * (5088046798758979194322944 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogP6) / ((1 : Rat) - (q11EdgeS001G032082F00LogY ^ 2))) = N3.frac (73033213987802674173420027319902444467023837606498967765824581128492663868024694525798944319694304177456635120374811242252446880489501953125) (39275986501464191614430081942935026818231307268081913944942931869020698567575568593730593328094365092820069364669476349666294565776680252750112581451975934083072) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39275986501464191614430081942935026818231307268081913944942931869020698567575568593730593328094365092820069364669476349666294565776680252750112581451975934083072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19637993250732095807215040971467513409115653634040956972471465934510349283787784296865296664047182546410034682334738174833147282888340126375056290725987967041536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (73033213987802674173420027319902444467023837606498967765824581128492663868024694525798944319694304177456635120374811242252446880489501953125 : Int) * (19637993250732095807215040971467513409115653634040956972471465934510349283787784296865296664047182546410034682334738174833147282888340126375056290725987967041536 : Int) = (73033213987802674173420027319902444467023837606498967765824581128492663868024694525798944319694304177456635120374811242252446880489501953125 : Int) * 1 * 39275986501464191614430081942935026818231307268081913944942931869020698567575568593730593328094365092820069364669476349666294565776680252750112581451975934083072 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogP6) / ((1 : Rat) - (q11EdgeS001G032082F00LogY ^ 2)))) = N3.frac (73033213987802674173420027319902444467023837606498967765824581128492663868024694525798944319694304177456635120374811242252446880489501953125) (19637993250732095807215040971467513409115653634040956972471465934510349283787784296865296664047182546410034682334738174833147282888340126375056290725987967041536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G032082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G032082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G032082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G032082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((578443950731 : Int) * 1099511627776 - (1156887901461 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G032082F00LogUp - q11EdgeS001G032082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1156887901461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1156887901461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1156887901461 : Int) = (1 : Int) * 1099511627776 * (1156887901461 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G032082F00LogUp - q11EdgeS001G032082F00LogDown) / q11EdgeS001G032082F00LogDown) = N3.frac (1) (1156887901461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (764207330913967255046424160169125860332524592160544670321826415060520181769567582545223321739433585596494799746513826466045070578672462087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19637993250732095807215040971467513409115653634040956972471465934510349283787784296865296664047182546410034682334738174833147282888340126375056290725987967041536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (648053777274159161638096352058427942500816569923351580091558375838841526364996881796554789913557024031531144517046359769493860335315224170376857593957602912370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((38873278046947730350876253832933878567848238124549577581284656189121352874730116169796310678536142745223073551763049925992784006510398120 : Int) * 19637993250732095807215040971467513409115653634040956972471465934510349283787784296865296664047182546410034682334738174833147282888340126375056290725987967041536 - (73033213987802674173420027319902444467023837606498967765824581128492663868024694525798944319694304177456635120374811242252446880489501953125 : Int) * 764207330913967255046424160169125860332524592160544670321826415060520181769567582545223321739433585596494799746513826466045070578672462087) * (648053777274159161638096352058427942500816569923351580091558375838841526364996881796554789913557024031531144517046359769493860335315224170376857593957602912370688 : Int) = (32964842987340017053907822981123400410802805843126274661090525203680237155243703934975074689187558760883775446979088833459744176418159822097066938933047983957755 : Int) * 764207330913967255046424160169125860332524592160544670321826415060520181769567582545223321739433585596494799746513826466045070578672462087 * 19637993250732095807215040971467513409115653634040956972471465934510349283787784296865296664047182546410034682334738174833147282888340126375056290725987967041536 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogP6) / ((1 : Rat) - (q11EdgeS001G032082F00LogY ^ 2))))) = N3.frac (32964842987340017053907822981123400410802805843126274661090525203680237155243703934975074689187558760883775446979088833459744176418159822097066938933047983957755) (648053777274159161638096352058427942500816569923351580091558375838841526364996881796554789913557024031531144517046359769493860335315224170376857593957602912370688) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G032082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (648053777274159161638096352058427942500816569923351580091558375838841526364996881796554789913557024031531144517046359769493860335315224170376857593957602912370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (309016121518210964983986068753446551561744961702037611051348865432186854536531868837621111828592788711324283846400432476756029288919078908146313473681260544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((32964842987340017053907822981123400410802805843126274661090525203680237155243703934975074689187558760883775446979088833459744176418159822097066938933047983957755 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 648053777274159161638096352058427942500816569923351580091558375838841526364996881796554789913557024031531144517046359769493860335315224170376857593957602912370688) * (309016121518210964983986068753446551561744961702037611051348865432186854536531868837621111828592788711324283846400432476756029288919078908146313473681260544000000000000000000000 : Int) = (658299822184447557849714177980294469083966475792271339126009542809500784111985067431941585773871986264728671394680386489171554083261102306943102734284448829460407182035730212919 : Int) * 648053777274159161638096352058427942500816569923351580091558375838841526364996881796554789913557024031531144517046359769493860335315224170376857593957602912370688 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogP6) / ((1 : Rat) - (q11EdgeS001G032082F00LogY ^ 2))))) + ((q11EdgeS001G032082F00LogK : Rat) * L2.lo)) = N3.frac (658299822184447557849714177980294469083966475792271339126009542809500784111985067431941585773871986264728671394680386489171554083261102306943102734284448829460407182035730212919) (309016121518210964983986068753446551561744961702037611051348865432186854536531868837621111828592788711324283846400432476756029288919078908146313473681260544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (764207330913967255046424160169125860332524592160544670321826415060520181769567582545223321739433585596494799746513826466045070578672462087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19637993250732095807215040971467513409115653634040956972471465934510349283787784296865296664047182546410034682334738174833147282888340126375056290725987967041536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (648053777274159161638096352058427942500816569923351580091558375838841526364996881796554789913557024031531144517046359769493860335315224170376857593957602912370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((38873278046947730350876253832933878567848238124549577581284656189121352874730116169796310678536142745223073551763049925992784006510398120 : Int) * 19637993250732095807215040971467513409115653634040956972471465934510349283787784296865296664047182546410034682334738174833147282888340126375056290725987967041536 + (73033213987802674173420027319902444467023837606498967765824581128492663868024694525798944319694304177456635120374811242252446880489501953125 : Int) * 764207330913967255046424160169125860332524592160544670321826415060520181769567582545223321739433585596494799746513826466045070578672462087) * (648053777274159161638096352058427942500816569923351580091558375838841526364996881796554789913557024031531144517046359769493860335315224170376857593957602912370688 : Int) = (32964842987340017058728015104318376906248527646239835995914098485709169027788126289455590504477188599586505772078912909171882094362897364085728433045355112864005 : Int) * 764207330913967255046424160169125860332524592160544670321826415060520181769567582545223321739433585596494799746513826466045070578672462087 * 19637993250732095807215040971467513409115653634040956972471465934510349283787784296865296664047182546410034682334738174833147282888340126375056290725987967041536 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogP6) / ((1 : Rat) - (q11EdgeS001G032082F00LogY ^ 2))))) = N3.frac (32964842987340017058728015104318376906248527646239835995914098485709169027788126289455590504477188599586505772078912909171882094362897364085728433045355112864005) (648053777274159161638096352058427942500816569923351580091558375838841526364996881796554789913557024031531144517046359769493860335315224170376857593957602912370688) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (648053777274159161638096352058427942500816569923351580091558375838841526364996881796554789913557024031531144517046359769493860335315224170376857593957602912370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1156887901461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (648053777274159161638096352058427942500816569923351580091558375838841526364996881796554789913557024031531144517046359769493860335315224170376857593957602912370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((32964842987340017058728015104318376906248527646239835995914098485709169027788126289455590504477188599586505772078912909171882094362897364085728433045355112864005 : Int) * 1156887901461 + (1 : Int) * 648053777274159161638096352058427942500816569923351580091558375838841526364996881796554789913557024031531144517046359769493860335315224170376857593957602912370688) * (648053777274159161638096352058427942500816569923351580091558375838841526364996881796554789913557024031531144517046359769493860335315224170376857593957602912370688 : Int) = (32964842987900186956309060719258414492112320525008656357888759151834710787391131053862761606359815092665947365030543725964687807375545100849019743084303790283013 : Int) * 648053777274159161638096352058427942500816569923351580091558375838841526364996881796554789913557024031531144517046359769493860335315224170376857593957602912370688 * 1156887901461 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogP6) / ((1 : Rat) - (q11EdgeS001G032082F00LogY ^ 2))))) + ((q11EdgeS001G032082F00LogUp - q11EdgeS001G032082F00LogDown) / q11EdgeS001G032082F00LogDown)) = N3.frac (32964842987900186956309060719258414492112320525008656357888759151834710787391131053862761606359815092665947365030543725964687807375545100849019743084303790283013) (648053777274159161638096352058427942500816569923351580091558375838841526364996881796554789913557024031531144517046359769493860335315224170376857593957602912370688) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G032082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (648053777274159161638096352058427942500816569923351580091558375838841526364996881796554789913557024031531144517046359769493860335315224170376857593957602912370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (309016121518210964983986068753446551561744961702037611051348865432186854536531868837621111828592788711324283846400432476756029288919078908146313473681260544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((32964842987900186956309060719258414492112320525008656357888759151834710787391131053862761606359815092665947365030543725964687807375545100849019743084303790283013 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 648053777274159161638096352058427942500816569923351580091558375838841526364996881796554789913557024031531144517046359769493860335315224170376857593957602912370688) * (309016121518210964983986068753446551561744961702037611051348865432186854536531868837621111828592788711324283846400432476756029288919078908146313473681260544000000000000000000000 : Int) = (658299822184714667675013154435009001729298718633065742929024624052026136767597108069150625221783843381986665230030483174866981531776290694842708668979311900347204406453356025801 : Int) * 648053777274159161638096352058427942500816569923351580091558375838841526364996881796554789913557024031531144517046359769493860335315224170376857593957602912370688 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogP6) / ((1 : Rat) - (q11EdgeS001G032082F00LogY ^ 2))))) + ((q11EdgeS001G032082F00LogUp - q11EdgeS001G032082F00LogDown) / q11EdgeS001G032082F00LogDown)) + ((q11EdgeS001G032082F00LogK : Rat) * L2.hi)) = N3.frac (658299822184714667675013154435009001729298718633065742929024624052026136767597108069150625221783843381986665230030483174866981531776290694842708668979311900347204406453356025801) (309016121518210964983986068753446551561744961702037611051348865432186854536531868837621111828592788711324283846400432476756029288919078908146313473681260544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (309016121518210964983986068753446551561744961702037611051348865432186854536531868837621111828592788711324283846400432476756029288919078908146313473681260544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2342299506894 : Int) * 309016121518210964983986068753446551561744961702037611051348865432186854536531868837621111828592788711324283846400432476756029288919078908146313473681260544000000000000000000000 ≤ (658299822184447557849714177980294469083966475792271339126009542809500784111985067431941585773871986264728671394680386489171554083261102306943102734284448829460407182035730212919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 271364519592692759695908768261718032102748002093857178406131839929556875423001878259792619718935772991417268795822707625454047111293704981525915943451934127866871799352754438144 rfl
  have hInt114 : (658299822184447557849714177980294469083966475792271339126009542809500784111985067431941585773871986264728671394680386489171554083261102306943102734284448829460407182035730212919 : Int) * 1099511627776 < ((2342299506894 : Int)+1) * 309016121518210964983986068753446551561744961702037611051348865432186854536531868837621111828592788711324283846400432476756029288919078908146313473681260544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37651601925518205288077300491728519458996959608180432645217025502629979113529990577828492109657015719907015050577724851301982177625373926620397530229326416133128200647245561855 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogP6) / ((1 : Rat) - (q11EdgeS001G032082F00LogY ^ 2))))) + ((q11EdgeS001G032082F00LogK : Rat) * L2.lo))) = N3.frac (2342299506894) 1099511627776 := root129_rdn_cert (2342299506894 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (309016121518210964983986068753446551561744961702037611051348865432186854536531868837621111828592788711324283846400432476756029288919078908146313473681260544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2342299506896 : Int)-1) * 309016121518210964983986068753446551561744961702037611051348865432186854536531868837621111828592788711324283846400432476756029288919078908146313473681260544000000000000000000000 < (658299822184714667675013154435009001729298718633065742929024624052026136767597108069150625221783843381986665230030483174866981531776290694842708668979311900347204406453356025801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256038756883922382301796037780617094759780382796376401000718105817809163449241246377133891057810687934051122677384363625743236461163648998678451405943165630529402946515764248575 rfl
  have hInt118 : (658299822184714667675013154435009001729298718633065742929024624052026136767597108069150625221783843381986665230030483174866981531776290694842708668979311900347204406453356025801 : Int) * 1099511627776 ≤ (2342299506896 : Int) * 309016121518210964983986068753446551561744961702037611051348865432186854536531868837621111828592788711324283846400432476756029288919078908146313473681260544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52977364634288582682190030972829456801964578905661210050630759614377691087290622460487220770782100777273161169016068851012792827755429909467862067738094913470597053484235751424 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogP6) / ((1 : Rat) - (q11EdgeS001G032082F00LogY ^ 2))))) + ((q11EdgeS001G032082F00LogUp - q11EdgeS001G032082F00LogDown) / q11EdgeS001G032082F00LogDown)) + ((q11EdgeS001G032082F00LogK : Rat) * L2.hi))) = N3.frac (2342299506896) 1099511627776 := root129_rup_cert (2342299506896 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G032082F00LogPositive.lo = N3.frac (1171149753447) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G032082F00LogPositive.hi = N3.frac (146393719181) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2342299506894 : Int) * 549755813888 = (1171149753447 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogP6) / ((1 : Rat) - (q11EdgeS001G032082F00LogY ^ 2))))) + ((q11EdgeS001G032082F00LogK : Rat) * L2.lo))) = q11EdgeS001G032082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2342299506896 : Int) * 68719476736 = (146393719181 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G032082F00LogY * q11EdgeS001G032082F00LogP6) / ((1 : Rat) - (q11EdgeS001G032082F00LogY ^ 2))))) + ((q11EdgeS001G032082F00LogUp - q11EdgeS001G032082F00LogDown) / q11EdgeS001G032082F00LogDown)) + ((q11EdgeS001G032082F00LogK : Rat) * L2.hi))) = q11EdgeS001G032082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G032082F00LogValue : QI := ⟨((1171149753447 : Rat) / 549755813888), ((146393719181 : Rat) / 68719476736)⟩
theorem q11EdgeS001G032082F00LogValue_exact : logI q11EdgeS001G032082F00LogArgument = q11EdgeS001G032082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G032082F00LogArgument q11EdgeS001G032082F00LogK q11EdgeS001G032082F00LogPositive q11EdgeS001G032082F00LogValue q11EdgeS001G032082F00LogK_exact q11EdgeS001G032082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F00LogArgument = N3.frac (211742780669454485944200268405004178222072841) (25155165114707730163477834798061346025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25155165114707730163477834798061346025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25155165114707730163477834798061346024999999 rfl
  have hInt7 : (0 : Int) * 25155165114707730163477834798061346025000000 < (211742780669454485944200268405004178222072841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211742780669454485944200268405004178222072840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G032082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082F00LogPositive.lo = N3.frac (1171149753447) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G032082F00LogPositive.hi = N3.frac (146393719181) (68719476736) := rfl
  have hBridge11 : q11EdgeS001G032082F00LogValue.lo = N3.frac (1171149753447) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G032082F00LogValue.hi = N3.frac (146393719181) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1171149753447 : Int) * 549755813888 = (1171149753447 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G032082F00LogPositive.lo = q11EdgeS001G032082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (146393719181 : Int) * 68719476736 = (146393719181 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS001G032082F00LogPositive.hi = q11EdgeS001G032082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G032082F00AtanMagnitude : Rat := ((2076774182841123069147 : Rat) / 91050709150000000000)
def q11EdgeS001G032082F00AtanReduced : Rat := ((91050709150000000000 : Rat) / 2076774182841123069147)
def q11EdgeS001G032082F00AtanRatio : Rat := ((91050709150000000000 : Rat) / 2076774182841123069147)
def q11EdgeS001G032082F00AtanDown : Rat := ((6025649915 : Rat) / 137438953472)
def q11EdgeS001G032082F00AtanUp : Rat := ((48205199321 : Rat) / 1099511627776)
def q11EdgeS001G032082F00AtanIndex : Nat := 0
theorem q11EdgeS001G032082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G032082F00AtanArgument = q11EdgeS001G032082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G032082F00AtanArgument = N3.frac (2076774182841123069147) (91050709150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (91050709150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91050709149999999999 rfl
  have hInt5 : (0 : Int) * 91050709150000000000 ≤ (2076774182841123069147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2076774182841123069147 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G032082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G032082F00AtanMagnitude = N3.frac (2076774182841123069147) (91050709150000000000) := rfl
  have hInt8 : (91050709150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91050709150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2076774182841123069147 : Int) * 91050709150000000000 = (2076774182841123069147 : Int) * 91050709150000000000 := rfl
  have hBridge11 : q11EdgeS001G032082F00AtanArgument = q11EdgeS001G032082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G032082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G032082F00AtanMagnitude = q11EdgeS001G032082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G032082F00AtanMagnitude = N3.frac (2076774182841123069147) (91050709150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (91050709150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91050709149999999999 rfl
  have hInt5 : (1 : Int) * 91050709150000000000 < (2076774182841123069147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1985723473691123069146 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G032082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (91050709150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2076774182841123069147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2076774182841123069147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 91050709150000000000 * (2076774182841123069147 : Int) = (91050709150000000000 : Int) * 1 * (2076774182841123069147 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G032082F00AtanMagnitude) = N3.frac (91050709150000000000) (2076774182841123069147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G032082F00AtanReduced = N3.frac (91050709150000000000) (2076774182841123069147) := rfl
  have hInt14 : (2076774182841123069147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2076774182841123069147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (91050709150000000000 : Int) * 2076774182841123069147 = (91050709150000000000 : Int) * 2076774182841123069147 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G032082F00AtanMagnitude) = q11EdgeS001G032082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G032082F00AtanIndex_exact : atIdx q11EdgeS001G032082F00AtanReduced = q11EdgeS001G032082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G032082F00AtanReduced = N3.frac (91050709150000000000) (2076774182841123069147) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2076774182841123069147 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2076774182841123069146 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (91050709150000000000 : Int) * 8 < (1 : Int) * 2076774182841123069147 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1348368509641123069146 rfl
  have hBridge13 : q11EdgeS001G032082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G032082F00AtanIndex]
theorem q11EdgeS001G032082F00AtanRatio_exact : (q11EdgeS001G032082F00AtanReduced - (q11EdgeS001G032082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G032082F00AtanReduced * ((q11EdgeS001G032082F00AtanIndex : Rat) / 4)) = q11EdgeS001G032082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G032082F00AtanReduced = N3.frac (91050709150000000000) (2076774182841123069147) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G032082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G032082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G032082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G032082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2076774182841123069147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2076774182841123069147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((91050709150000000000 : Int) * 1 - (0 : Int) * 2076774182841123069147) * (2076774182841123069147 : Int) = (91050709150000000000 : Int) * 2076774182841123069147 * 1 := rfl
  have hBridge16 : (q11EdgeS001G032082F00AtanReduced - ((q11EdgeS001G032082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (91050709150000000000) (2076774182841123069147) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2076774182841123069147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91050709150000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2076774182841123069147 * 1 := rfl
  have hBridge22 : (q11EdgeS001G032082F00AtanReduced * ((q11EdgeS001G032082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G032082F00AtanReduced * ((q11EdgeS001G032082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2076774182841123069147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2076774182841123069147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (91050709150000000000 : Int) * 1 * (2076774182841123069147 : Int) = (91050709150000000000 : Int) * 2076774182841123069147 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082F00AtanReduced - ((q11EdgeS001G032082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082F00AtanReduced * ((q11EdgeS001G032082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (91050709150000000000) (2076774182841123069147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G032082F00AtanRatio = N3.frac (91050709150000000000) (2076774182841123069147) := rfl
  have hInt35 : (2076774182841123069147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2076774182841123069147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (91050709150000000000 : Int) * 2076774182841123069147 = (91050709150000000000 : Int) * 2076774182841123069147 := rfl
  have hBridge38 : ((q11EdgeS001G032082F00AtanReduced - ((q11EdgeS001G032082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082F00AtanReduced * ((q11EdgeS001G032082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G032082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G032082F00AtanDown_exact : rdn q11EdgeS001G032082F00AtanRatio = q11EdgeS001G032082F00AtanDown := by
  have hBridge1 : q11EdgeS001G032082F00AtanRatio = N3.frac (91050709150000000000) (2076774182841123069147) := rfl
  have hInt2 : 0 < (2076774182841123069147 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (48205199320 : Int) * 2076774182841123069147 ≤ (91050709150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1189175909518722619960 rfl
  have hInt4 : (91050709150000000000 : Int) * 1099511627776 < ((48205199320 : Int)+1) * 2076774182841123069147 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 887598273322400449186 rfl
  have hBridge5 : (rdn q11EdgeS001G032082F00AtanRatio) = N3.frac (48205199320) 1099511627776 := root129_rdn_cert (48205199320 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082F00AtanDown = N3.frac (6025649915) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48205199320 : Int) * 137438953472 = (6025649915 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G032082F00AtanRatio) = q11EdgeS001G032082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G032082F00AtanUp_exact : rup q11EdgeS001G032082F00AtanRatio = q11EdgeS001G032082F00AtanUp := by
  have hBridge1 : q11EdgeS001G032082F00AtanRatio = N3.frac (91050709150000000000) (2076774182841123069147) := rfl
  have hInt2 : 0 < (2076774182841123069147 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((48205199321 : Int)-1) * 2076774182841123069147 < (91050709150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1189175909518722619959 rfl
  have hInt4 : (91050709150000000000 : Int) * 1099511627776 ≤ (48205199321 : Int) * 2076774182841123069147 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 887598273322400449187 rfl
  have hBridge5 : (rup q11EdgeS001G032082F00AtanRatio) = N3.frac (48205199321) 1099511627776 := root129_rup_cert (48205199321 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082F00AtanUp = N3.frac (48205199321) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48205199321 : Int) * 1099511627776 = (48205199321 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G032082F00AtanRatio) = q11EdgeS001G032082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G032082F00AtanH0 : Rat := ((1665534378844735694637712794914915007882772193590073708922811643285252128754433884320494549107200029432029257692857 : Rat) / (693 * 2 ^ 370))
def q11EdgeS001G032082F00AtanH1 : Rat := ((29375835420859762991337663243667114862664149424158517025818047268036750994579598760006457951 : Rat) / (693 * 2 ^ 296))
def q11EdgeS001G032082F00AtanH2 : Rat := ((4664407463583986467922876561181534781265315571456943098150309616802797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G032082F00AtanH3 : Rat := ((35271653200937822190383722155173446052212909519 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G032082F00AtanH4 : Rat := ((207457349134181133837599 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G032082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082F00AtanP1 : Rat := ((36308456898139507225 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G032082F00AtanP2 : Rat := ((1318304042324054366535763638365827200625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G032082F00AtanP3 : Rat := ((47865585499366008654623379014545833318453131248838712015625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G032082F00AtanP4 : Rat := ((1737925548007942126568704716499487595114990347823167225406241288217124000390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G032082F00AtanP5 : Rat := ((63101394852021849634657468118749153553161557625939911188835357203746816253503939142556645009765625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G032082F00AtanP6 : Rat := ((2291114275197117516103632582065311114661722631575282931018848970877375953710452093768844253936908941345153750244140625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G032082F00AtanH6_exact : hsum (-q11EdgeS001G032082F00AtanDown ^ 2) 6 0 = q11EdgeS001G032082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G032082F00AtanDown = N3.frac (6025649915) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6025649915 : Int) * (6025649915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (36308456898139507225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F00AtanDown ^ 2) = (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) := pow_two q11EdgeS001G032082F00AtanDown
  have hBridge8 : (q11EdgeS001G032082F00AtanDown ^ 2) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F00AtanDown ^ 2)) = N3.frac (-36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G032082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G032082F00AtanH5_exact : hsum (-q11EdgeS001G032082F00AtanDown ^ 2) 5 1 = q11EdgeS001G032082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G032082F00AtanDown = N3.frac (6025649915) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6025649915 : Int) * (6025649915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (36308456898139507225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F00AtanDown ^ 2) = (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) := pow_two q11EdgeS001G032082F00AtanDown
  have hBridge8 : (q11EdgeS001G032082F00AtanDown ^ 2) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F00AtanDown ^ 2)) = N3.frac (-36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-36308456898139507225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F00AtanDown ^ 2)) * q11EdgeS001G032082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082F00AtanDown ^ 2)) * q11EdgeS001G032082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082F00AtanDown ^ 2)) * q11EdgeS001G032082F00AtanH6)) = q11EdgeS001G032082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F00AtanDown ^ 2) 5 0 q11EdgeS001G032082F00AtanH6 q11EdgeS001G032082F00AtanH5 q11EdgeS001G032082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4556b70f8505d208 : q11EdgeS001G032082F00AtanH4 = N3.frac (207457349134181133837599) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G032082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F00AtanH4_exact : hsum (-q11EdgeS001G032082F00AtanDown ^ 2) 4 2 = q11EdgeS001G032082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G032082F00AtanDown = N3.frac (6025649915) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6025649915 : Int) * (6025649915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (36308456898139507225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F00AtanDown ^ 2) = (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) := pow_two q11EdgeS001G032082F00AtanDown
  have hBridge8 : (q11EdgeS001G032082F00AtanDown ^ 2) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F00AtanDown ^ 2)) = N3.frac (-36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F00AtanH4 = N3.frac (207457349134181133837599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4556b70f8505d208
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-36308456898139507225 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-36308456898139507225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F00AtanDown ^ 2)) * q11EdgeS001G032082F00AtanH5) = N3.frac (-36308456898139507225) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-36308456898139507225 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207457349134181133837599 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082F00AtanDown ^ 2)) * q11EdgeS001G032082F00AtanH5)) = N3.frac (207457349134181133837599) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207457349134181133837599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207457349134181133837599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082F00AtanDown ^ 2)) * q11EdgeS001G032082F00AtanH5)) = q11EdgeS001G032082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F00AtanDown ^ 2) 4 1 q11EdgeS001G032082F00AtanH5 q11EdgeS001G032082F00AtanH4 q11EdgeS001G032082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3e7385a19f97095c : q11EdgeS001G032082F00AtanH3 = N3.frac (35271653200937822190383722155173446052212909519) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G032082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F00AtanH3_exact : hsum (-q11EdgeS001G032082F00AtanDown ^ 2) 3 3 = q11EdgeS001G032082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G032082F00AtanDown = N3.frac (6025649915) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6025649915 : Int) * (6025649915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (36308456898139507225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F00AtanDown ^ 2) = (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) := pow_two q11EdgeS001G032082F00AtanDown
  have hBridge8 : (q11EdgeS001G032082F00AtanDown ^ 2) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F00AtanDown ^ 2)) = N3.frac (-36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F00AtanH3 = N3.frac (35271653200937822190383722155173446052212909519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_3e7385a19f97095c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F00AtanH4 = N3.frac (207457349134181133837599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4556b70f8505d208
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-36308456898139507225 : Int) * (207457349134181133837599 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-7532456219240695115550798385936939037152775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F00AtanDown ^ 2)) * q11EdgeS001G032082F00AtanH4) = N3.frac (-7532456219240695115550798385936939037152775) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-7532456219240695115550798385936939037152775 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35271653200937822190383722155173446052212909519 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082F00AtanDown ^ 2)) * q11EdgeS001G032082F00AtanH4)) = N3.frac (35271653200937822190383722155173446052212909519) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35271653200937822190383722155173446052212909519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35271653200937822190383722155173446052212909519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082F00AtanDown ^ 2)) * q11EdgeS001G032082F00AtanH4)) = q11EdgeS001G032082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F00AtanDown ^ 2) 3 2 q11EdgeS001G032082F00AtanH4 q11EdgeS001G032082F00AtanH3 q11EdgeS001G032082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d810f5127f264b26 : q11EdgeS001G032082F00AtanH2 = N3.frac (4664407463583986467922876561181534781265315571456943098150309616802797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G032082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F00AtanH2_exact : hsum (-q11EdgeS001G032082F00AtanDown ^ 2) 2 4 = q11EdgeS001G032082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G032082F00AtanDown = N3.frac (6025649915) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6025649915 : Int) * (6025649915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (36308456898139507225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F00AtanDown ^ 2) = (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) := pow_two q11EdgeS001G032082F00AtanDown
  have hBridge8 : (q11EdgeS001G032082F00AtanDown ^ 2) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F00AtanDown ^ 2)) = N3.frac (-36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F00AtanH2 = N3.frac (4664407463583986467922876561181534781265315571456943098150309616802797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d810f5127f264b26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F00AtanH3 = N3.frac (35271653200937822190383722155173446052212909519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_3e7385a19f97095c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-36308456898139507225 : Int) * (35271653200937822190383722155173446052212909519 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-1280659299972375300636760528923246588463939949642216840178171774775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F00AtanDown ^ 2)) * q11EdgeS001G032082F00AtanH3) = N3.frac (-1280659299972375300636760528923246588463939949642216840178171774775) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-1280659299972375300636760528923246588463939949642216840178171774775 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4664407463583986467922876561181534781265315571456943098150309616802797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082F00AtanDown ^ 2)) * q11EdgeS001G032082F00AtanH3)) = N3.frac (4664407463583986467922876561181534781265315571456943098150309616802797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4664407463583986467922876561181534781265315571456943098150309616802797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4664407463583986467922876561181534781265315571456943098150309616802797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082F00AtanDown ^ 2)) * q11EdgeS001G032082F00AtanH3)) = q11EdgeS001G032082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F00AtanDown ^ 2) 2 3 q11EdgeS001G032082F00AtanH3 q11EdgeS001G032082F00AtanH2 q11EdgeS001G032082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_428f8447fde30674 : q11EdgeS001G032082F00AtanH1 = N3.frac (29375835420859762991337663243667114862664149424158517025818047268036750994579598760006457951) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G032082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F00AtanH1_exact : hsum (-q11EdgeS001G032082F00AtanDown ^ 2) 1 5 = q11EdgeS001G032082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G032082F00AtanDown = N3.frac (6025649915) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6025649915 : Int) * (6025649915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (36308456898139507225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F00AtanDown ^ 2) = (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) := pow_two q11EdgeS001G032082F00AtanDown
  have hBridge8 : (q11EdgeS001G032082F00AtanDown ^ 2) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F00AtanDown ^ 2)) = N3.frac (-36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F00AtanH1 = N3.frac (29375835420859762991337663243667114862664149424158517025818047268036750994579598760006457951) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_428f8447fde30674
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F00AtanH2 = N3.frac (4664407463583986467922876561181534781265315571456943098150309616802797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d810f5127f264b26
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-36308456898139507225 : Int) * (4664407463583986467922876561181534781265315571456943098150309616802797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-33871487469379879163021382743282337516425509393437592741230469517129020753574935516341665 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F00AtanDown ^ 2)) * q11EdgeS001G032082F00AtanH2) = N3.frac (-33871487469379879163021382743282337516425509393437592741230469517129020753574935516341665) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-33871487469379879163021382743282337516425509393437592741230469517129020753574935516341665 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29375835420859762991337663243667114862664149424158517025818047268036750994579598760006457951 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082F00AtanDown ^ 2)) * q11EdgeS001G032082F00AtanH2)) = N3.frac (29375835420859762991337663243667114862664149424158517025818047268036750994579598760006457951) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29375835420859762991337663243667114862664149424158517025818047268036750994579598760006457951 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29375835420859762991337663243667114862664149424158517025818047268036750994579598760006457951 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082F00AtanDown ^ 2)) * q11EdgeS001G032082F00AtanH2)) = q11EdgeS001G032082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F00AtanDown ^ 2) 1 4 q11EdgeS001G032082F00AtanH2 q11EdgeS001G032082F00AtanH1 q11EdgeS001G032082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8276b3b57978828a : q11EdgeS001G032082F00AtanH0 = N3.frac (1665534378844735694637712794914915007882772193590073708922811643285252128754433884320494549107200029432029257692857) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G032082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F00AtanH0_exact : hsum (-q11EdgeS001G032082F00AtanDown ^ 2) 0 6 = q11EdgeS001G032082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G032082F00AtanDown = N3.frac (6025649915) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6025649915 : Int) * (6025649915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (36308456898139507225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F00AtanDown ^ 2) = (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) := pow_two q11EdgeS001G032082F00AtanDown
  have hBridge8 : (q11EdgeS001G032082F00AtanDown ^ 2) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F00AtanDown ^ 2)) = N3.frac (-36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F00AtanH0 = N3.frac (1665534378844735694637712794914915007882772193590073708922811643285252128754433884320494549107200029432029257692857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8276b3b57978828a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F00AtanH1 = N3.frac (29375835420859762991337663243667114862664149424158517025818047268036750994579598760006457951) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_428f8447fde30674
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-36308456898139507225 : Int) * (29375835420859762991337663243667114862664149424158517025818047268036750994579598760006457951 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-1066591254225126535955099945895805527888164956835137566944663425092426155695934631537098514580154837928823195975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F00AtanDown ^ 2)) * q11EdgeS001G032082F00AtanH1) = N3.frac (-1066591254225126535955099945895805527888164956835137566944663425092426155695934631537098514580154837928823195975) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-1066591254225126535955099945895805527888164956835137566944663425092426155695934631537098514580154837928823195975 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1665534378844735694637712794914915007882772193590073708922811643285252128754433884320494549107200029432029257692857 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082F00AtanDown ^ 2)) * q11EdgeS001G032082F00AtanH1)) = N3.frac (1665534378844735694637712794914915007882772193590073708922811643285252128754433884320494549107200029432029257692857) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1665534378844735694637712794914915007882772193590073708922811643285252128754433884320494549107200029432029257692857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1665534378844735694637712794914915007882772193590073708922811643285252128754433884320494549107200029432029257692857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082F00AtanDown ^ 2)) * q11EdgeS001G032082F00AtanH1)) = q11EdgeS001G032082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F00AtanDown ^ 2) 0 5 q11EdgeS001G032082F00AtanH1 q11EdgeS001G032082F00AtanH0 q11EdgeS001G032082F00AtanH1_exact hBridge33
theorem q11EdgeS001G032082F00AtanP0_exact : (q11EdgeS001G032082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G032082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G032082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_44f3e3e45f9a9fcc : q11EdgeS001G032082F00AtanP1 = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G032082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F00AtanP1_exact : (q11EdgeS001G032082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G032082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G032082F00AtanP1 = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_44f3e3e45f9a9fcc
  have hBridge2 : q11EdgeS001G032082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082F00AtanDown = N3.frac (6025649915) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6025649915 : Int) * (6025649915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (36308456898139507225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F00AtanDown ^ 2) = (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) := pow_two q11EdgeS001G032082F00AtanDown
  have hBridge10 : (q11EdgeS001G032082F00AtanDown ^ 2) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (36308456898139507225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (36308456898139507225 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F00AtanP0 * (q11EdgeS001G032082F00AtanDown ^ 2)) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36308456898139507225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (36308456898139507225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F00AtanP0 * (q11EdgeS001G032082F00AtanDown ^ 2)) = q11EdgeS001G032082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F00AtanDown ^ 2) 0 q11EdgeS001G032082F00AtanP0 q11EdgeS001G032082F00AtanP1 q11EdgeS001G032082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ad6626261dd73736 : q11EdgeS001G032082F00AtanP2 = N3.frac (1318304042324054366535763638365827200625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G032082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F00AtanP2_exact : (q11EdgeS001G032082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G032082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G032082F00AtanP2 = N3.frac (1318304042324054366535763638365827200625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ad6626261dd73736
  have hBridge2 : q11EdgeS001G032082F00AtanP1 = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_44f3e3e45f9a9fcc
  have hBridge3 : q11EdgeS001G032082F00AtanDown = N3.frac (6025649915) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6025649915 : Int) * (6025649915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (36308456898139507225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F00AtanDown ^ 2) = (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) := pow_two q11EdgeS001G032082F00AtanDown
  have hBridge10 : (q11EdgeS001G032082F00AtanDown ^ 2) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36308456898139507225 : Int) * (36308456898139507225 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (1318304042324054366535763638365827200625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F00AtanP1 * (q11EdgeS001G032082F00AtanDown ^ 2)) = N3.frac (1318304042324054366535763638365827200625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1318304042324054366535763638365827200625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (1318304042324054366535763638365827200625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F00AtanP1 * (q11EdgeS001G032082F00AtanDown ^ 2)) = q11EdgeS001G032082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F00AtanDown ^ 2) 1 q11EdgeS001G032082F00AtanP1 q11EdgeS001G032082F00AtanP2 q11EdgeS001G032082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_316bba5e163f38cc : q11EdgeS001G032082F00AtanP3 = N3.frac (47865585499366008654623379014545833318453131248838712015625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G032082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F00AtanP3_exact : (q11EdgeS001G032082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G032082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G032082F00AtanP3 = N3.frac (47865585499366008654623379014545833318453131248838712015625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_316bba5e163f38cc
  have hBridge2 : q11EdgeS001G032082F00AtanP2 = N3.frac (1318304042324054366535763638365827200625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ad6626261dd73736
  have hBridge3 : q11EdgeS001G032082F00AtanDown = N3.frac (6025649915) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6025649915 : Int) * (6025649915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (36308456898139507225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F00AtanDown ^ 2) = (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) := pow_two q11EdgeS001G032082F00AtanDown
  have hBridge10 : (q11EdgeS001G032082F00AtanDown ^ 2) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1318304042324054366535763638365827200625 : Int) * (36308456898139507225 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (47865585499366008654623379014545833318453131248838712015625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F00AtanP2 * (q11EdgeS001G032082F00AtanDown ^ 2)) = N3.frac (47865585499366008654623379014545833318453131248838712015625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47865585499366008654623379014545833318453131248838712015625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (47865585499366008654623379014545833318453131248838712015625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F00AtanP2 * (q11EdgeS001G032082F00AtanDown ^ 2)) = q11EdgeS001G032082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F00AtanDown ^ 2) 2 q11EdgeS001G032082F00AtanP2 q11EdgeS001G032082F00AtanP3 q11EdgeS001G032082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_926f46117f21bd6d : q11EdgeS001G032082F00AtanP4 = N3.frac (1737925548007942126568704716499487595114990347823167225406241288217124000390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G032082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F00AtanP4_exact : (q11EdgeS001G032082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G032082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G032082F00AtanP4 = N3.frac (1737925548007942126568704716499487595114990347823167225406241288217124000390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_926f46117f21bd6d
  have hBridge2 : q11EdgeS001G032082F00AtanP3 = N3.frac (47865585499366008654623379014545833318453131248838712015625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_316bba5e163f38cc
  have hBridge3 : q11EdgeS001G032082F00AtanDown = N3.frac (6025649915) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6025649915 : Int) * (6025649915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (36308456898139507225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F00AtanDown ^ 2) = (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) := pow_two q11EdgeS001G032082F00AtanDown
  have hBridge10 : (q11EdgeS001G032082F00AtanDown ^ 2) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47865585499366008654623379014545833318453131248838712015625 : Int) * (36308456898139507225 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (1737925548007942126568704716499487595114990347823167225406241288217124000390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F00AtanP3 * (q11EdgeS001G032082F00AtanDown ^ 2)) = N3.frac (1737925548007942126568704716499487595114990347823167225406241288217124000390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1737925548007942126568704716499487595114990347823167225406241288217124000390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (1737925548007942126568704716499487595114990347823167225406241288217124000390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F00AtanP3 * (q11EdgeS001G032082F00AtanDown ^ 2)) = q11EdgeS001G032082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F00AtanDown ^ 2) 3 q11EdgeS001G032082F00AtanP3 q11EdgeS001G032082F00AtanP4 q11EdgeS001G032082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_eb538f29116057cb : q11EdgeS001G032082F00AtanP5 = N3.frac (63101394852021849634657468118749153553161557625939911188835357203746816253503939142556645009765625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G032082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F00AtanP5_exact : (q11EdgeS001G032082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G032082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G032082F00AtanP5 = N3.frac (63101394852021849634657468118749153553161557625939911188835357203746816253503939142556645009765625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_eb538f29116057cb
  have hBridge2 : q11EdgeS001G032082F00AtanP4 = N3.frac (1737925548007942126568704716499487595114990347823167225406241288217124000390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_926f46117f21bd6d
  have hBridge3 : q11EdgeS001G032082F00AtanDown = N3.frac (6025649915) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6025649915 : Int) * (6025649915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (36308456898139507225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F00AtanDown ^ 2) = (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) := pow_two q11EdgeS001G032082F00AtanDown
  have hBridge10 : (q11EdgeS001G032082F00AtanDown ^ 2) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1737925548007942126568704716499487595114990347823167225406241288217124000390625 : Int) * (36308456898139507225 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (63101394852021849634657468118749153553161557625939911188835357203746816253503939142556645009765625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F00AtanP4 * (q11EdgeS001G032082F00AtanDown ^ 2)) = N3.frac (63101394852021849634657468118749153553161557625939911188835357203746816253503939142556645009765625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63101394852021849634657468118749153553161557625939911188835357203746816253503939142556645009765625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (63101394852021849634657468118749153553161557625939911188835357203746816253503939142556645009765625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F00AtanP4 * (q11EdgeS001G032082F00AtanDown ^ 2)) = q11EdgeS001G032082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F00AtanDown ^ 2) 4 q11EdgeS001G032082F00AtanP4 q11EdgeS001G032082F00AtanP5 q11EdgeS001G032082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9a22bba4a4f74f7b : q11EdgeS001G032082F00AtanP6 = N3.frac (2291114275197117516103632582065311114661722631575282931018848970877375953710452093768844253936908941345153750244140625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G032082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F00AtanP6_exact : (q11EdgeS001G032082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G032082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G032082F00AtanP6 = N3.frac (2291114275197117516103632582065311114661722631575282931018848970877375953710452093768844253936908941345153750244140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_9a22bba4a4f74f7b
  have hBridge2 : q11EdgeS001G032082F00AtanP5 = N3.frac (63101394852021849634657468118749153553161557625939911188835357203746816253503939142556645009765625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_eb538f29116057cb
  have hBridge3 : q11EdgeS001G032082F00AtanDown = N3.frac (6025649915) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6025649915 : Int) * (6025649915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (36308456898139507225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F00AtanDown ^ 2) = (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanDown) := pow_two q11EdgeS001G032082F00AtanDown
  have hBridge10 : (q11EdgeS001G032082F00AtanDown ^ 2) = N3.frac (36308456898139507225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63101394852021849634657468118749153553161557625939911188835357203746816253503939142556645009765625 : Int) * (36308456898139507225 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (2291114275197117516103632582065311114661722631575282931018848970877375953710452093768844253936908941345153750244140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F00AtanP5 * (q11EdgeS001G032082F00AtanDown ^ 2)) = N3.frac (2291114275197117516103632582065311114661722631575282931018848970877375953710452093768844253936908941345153750244140625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2291114275197117516103632582065311114661722631575282931018848970877375953710452093768844253936908941345153750244140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (2291114275197117516103632582065311114661722631575282931018848970877375953710452093768844253936908941345153750244140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F00AtanP5 * (q11EdgeS001G032082F00AtanDown ^ 2)) = q11EdgeS001G032082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F00AtanDown ^ 2) 5 q11EdgeS001G032082F00AtanP5 q11EdgeS001G032082F00AtanP6 q11EdgeS001G032082F00AtanP5_exact hBridge19
def q11EdgeS001G032082F00AtanSeries : QI := ⟨((2464452936731968157170622403781997033971989750675619613544802090742816211233689627906881842349134740846536607728752171170239992090566370670059799385 : Rat) / (9009 * 2 ^ 481)), ((2464452936783125129954816515242399821592999806664100167445112889892851387564232152916726283909714838401815873952025633087404656934418514181854248103 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS001G032082F00AtanShifted : QI := ⟨((2464452936731968157170622403781997033971989750675619613544802090742816211233689627906881842349134740846536607728752171170239992090566370670059799385 : Rat) / (9009 * 2 ^ 481)), ((2464452936783125129954816515242399821592999806664100167445112889892851387564232152916726283909714838401815873952025633087404656934418514181854248103 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS001G032082F00AtanPositive : QI := ⟨((8191029856898393109406640435661281953106575191709916065007946837163961579806005312680791995346465797370427464752200935199712915736132668253200162130779831256762889 : Rat) / (859165191650390625 * 2 ^ 481)), ((8191029856903271818538399358081628263507173541321250570698063910778341694104963516521285596335888860865292657456236069858426587713040366519081257716311741354194423 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G032082F00AtanValue : QI := ⟨((419733619305 : Rat) / 274877906944), ((839467238611 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d6e2dd8a6f76525b : q11EdgeS001G032082F00AtanSeries.lo = N3.frac (2464452936731968157170622403781997033971989750675619613544802090742816211233689627906881842349134740846536607728752171170239992090566370670059799385) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G032082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02c8eb407e235e3c : q11EdgeS001G032082F00AtanSeries.hi = N3.frac (2464452936783125129954816515242399821592999806664100167445112889892851387564232152916726283909714838401815873952025633087404656934418514181854248103) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G032082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F00AtanSeries_exact : atser q11EdgeS001G032082F00AtanRatio = q11EdgeS001G032082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G032082F00AtanRatio q11EdgeS001G032082F00AtanDown q11EdgeS001G032082F00AtanUp q11EdgeS001G032082F00AtanH0 q11EdgeS001G032082F00AtanP6 q11EdgeS001G032082F00AtanSeries
    q11EdgeS001G032082F00AtanDown_exact q11EdgeS001G032082F00AtanUp_exact q11EdgeS001G032082F00AtanH0_exact q11EdgeS001G032082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F00AtanDown = N3.frac (6025649915) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G032082F00AtanUp = N3.frac (48205199321) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G032082F00AtanH0 = N3.frac (1665534378844735694637712794914915007882772193590073708922811643285252128754433884320494549107200029432029257692857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8276b3b57978828a
  have hBridge7 : q11EdgeS001G032082F00AtanP6 = N3.frac (2291114275197117516103632582065311114661722631575282931018848970877375953710452093768844253936908941345153750244140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_9a22bba4a4f74f7b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (6025649915 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6025649915 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G032082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (6025649915 : Int) * (1665534378844735694637712794914915007882772193590073708922811643285252128754433884320494549107200029432029257692857 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (10035927088315359436591200058473470049481050598270391189014474719922789810382723590928907812585763183235104594894476878157155 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanH0) = N3.frac (10035927088315359436591200058473470049481050598270391189014474719922789810382723590928907812585763183235104594894476878157155) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6025649915 : Int) * (2291114275197117516103632582065311114661722631575282931018848970877375953710452093768844253936908941345153750244140625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (13805452537596797769154864799313072442509964228705179909394678164765097890898429593429808408383173777779165680820537186279296875 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanP6) = N3.frac (13805452537596797769154864799313072442509964228705179909394678164765097890898429593429808408383173777779165680820537186279296875) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13805452537596797769154864799313072442509964228705179909394678164765097890898429593429808408383173777779165680820537186279296875 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (13805452537596797769154864799313072442509964228705179909394678164765097890898429593429808408383173777779165680820537186279296875 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanP6) / (13 : Rat)) = N3.frac (13805452537596797769154864799313072442509964228705179909394678164765097890898429593429808408383173777779165680820537186279296875) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((10035927088315359436591200058473470049481050598270391189014474719922789810382723590928907812585763183235104594894476878157155 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (13805452537596797769154864799313072442509964228705179909394678164765097890898429593429808408383173777779165680820537186279296875 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (2464452936731968157170622403781997033971989750675619613544802090742816211233689627906881842349134740846536607728752171170239992090566370670059799385 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanH0) - ((q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanP6) / (13 : Rat))) = N3.frac (2464452936731968157170622403781997033971989750675619613544802090742816211233689627906881842349134740846536607728752171170239992090566370670059799385) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((10035927088315359436591200058473470049481050598270391189014474719922789810382723590928907812585763183235104594894476878157155 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (13805452537596797769154864799313072442509964228705179909394678164765097890898429593429808408383173777779165680820537186279296875 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (2464452936731968176304979620891158742020632362523538018863612511728195565654713564271307519134358157340251061747831027172163625707830910853165268135 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanH0) + ((q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanP6) / (13 : Rat))) = N3.frac (2464452936731968176304979620891158742020632362523538018863612511728195565654713564271307519134358157340251061747831027172163625707830910853165268135) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((48205199321 : Int) * 137438953472 - (6025649915 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G032082F00AtanUp - q11EdgeS001G032082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2464452936731968176304979620891158742020632362523538018863612511728195565654713564271307519134358157340251061747831027172163625707830910853165268135 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (2464452936783125129954816515242399821592999806664100167445112889892851387564232152916726283909714838401815873952025633087404656934418514181854248103 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanH0) + ((q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G032082F00AtanUp - q11EdgeS001G032082F00AtanDown)) = N3.frac (2464452936783125129954816515242399821592999806664100167445112889892851387564232152916726283909714838401815873952025633087404656934418514181854248103) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G032082F00AtanSeries.lo = N3.frac (2464452936731968157170622403781997033971989750675619613544802090742816211233689627906881842349134740846536607728752171170239992090566370670059799385) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d6e2dd8a6f76525b
  have hBridge52 : q11EdgeS001G032082F00AtanSeries.hi = N3.frac (2464452936783125129954816515242399821592999806664100167445112889892851387564232152916726283909714838401815873952025633087404656934418514181854248103) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_02c8eb407e235e3c
  have hInt53 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2464452936731968157170622403781997033971989750675619613544802090742816211233689627906881842349134740846536607728752171170239992090566370670059799385 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (2464452936731968157170622403781997033971989750675619613544802090742816211233689627906881842349134740846536607728752171170239992090566370670059799385 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanH0) - ((q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanP6) / (13 : Rat))) = q11EdgeS001G032082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2464452936783125129954816515242399821592999806664100167445112889892851387564232152916726283909714838401815873952025633087404656934418514181854248103 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (2464452936783125129954816515242399821592999806664100167445112889892851387564232152916726283909714838401815873952025633087404656934418514181854248103 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanH0) + ((q11EdgeS001G032082F00AtanDown * q11EdgeS001G032082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G032082F00AtanUp - q11EdgeS001G032082F00AtanDown)) = q11EdgeS001G032082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4608e863c55ffcaf : q11EdgeS001G032082F00AtanShifted.lo = N3.frac (2464452936731968157170622403781997033971989750675619613544802090742816211233689627906881842349134740846536607728752171170239992090566370670059799385) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G032082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c9b69f40963943b9 : q11EdgeS001G032082F00AtanShifted.hi = N3.frac (2464452936783125129954816515242399821592999806664100167445112889892851387564232152916726283909714838401815873952025633087404656934418514181854248103) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G032082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F00AtanShifted_exact : atanS q11EdgeS001G032082F00AtanReduced = q11EdgeS001G032082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G032082F00AtanReduced q11EdgeS001G032082F00AtanRatio q11EdgeS001G032082F00AtanIndex q11EdgeS001G032082F00AtanSeries q11EdgeS001G032082F00AtanShifted
    q11EdgeS001G032082F00AtanIndex_exact q11EdgeS001G032082F00AtanRatio_exact q11EdgeS001G032082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F00AtanSeries.lo = N3.frac (2464452936731968157170622403781997033971989750675619613544802090742816211233689627906881842349134740846536607728752171170239992090566370670059799385) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d6e2dd8a6f76525b
  have hBridge5 : q11EdgeS001G032082F00AtanSeries.hi = N3.frac (2464452936783125129954816515242399821592999806664100167445112889892851387564232152916726283909714838401815873952025633087404656934418514181854248103) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_02c8eb407e235e3c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (2464452936731968157170622403781997033971989750675619613544802090742816211233689627906881842349134740846536607728752171170239992090566370670059799385 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (2464452936731968157170622403781997033971989750675619613544802090742816211233689627906881842349134740846536607728752171170239992090566370670059799385 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G032082F00AtanSeries.lo) = N3.frac (2464452936731968157170622403781997033971989750675619613544802090742816211233689627906881842349134740846536607728752171170239992090566370670059799385) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (2464452936783125129954816515242399821592999806664100167445112889892851387564232152916726283909714838401815873952025633087404656934418514181854248103 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (2464452936783125129954816515242399821592999806664100167445112889892851387564232152916726283909714838401815873952025633087404656934418514181854248103 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G032082F00AtanSeries.hi) = N3.frac (2464452936783125129954816515242399821592999806664100167445112889892851387564232152916726283909714838401815873952025633087404656934418514181854248103) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G032082F00AtanShifted.lo = N3.frac (2464452936731968157170622403781997033971989750675619613544802090742816211233689627906881842349134740846536607728752171170239992090566370670059799385) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4608e863c55ffcaf
  have hBridge17 : q11EdgeS001G032082F00AtanShifted.hi = N3.frac (2464452936783125129954816515242399821592999806664100167445112889892851387564232152916726283909714838401815873952025633087404656934418514181854248103) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c9b69f40963943b9
  have hInt18 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2464452936731968157170622403781997033971989750675619613544802090742816211233689627906881842349134740846536607728752171170239992090566370670059799385 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (2464452936731968157170622403781997033971989750675619613544802090742816211233689627906881842349134740846536607728752171170239992090566370670059799385 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G032082F00AtanSeries.lo) = q11EdgeS001G032082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2464452936783125129954816515242399821592999806664100167445112889892851387564232152916726283909714838401815873952025633087404656934418514181854248103 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (2464452936783125129954816515242399821592999806664100167445112889892851387564232152916726283909714838401815873952025633087404656934418514181854248103 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G032082F00AtanSeries.hi) = q11EdgeS001G032082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G032082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5898a344ab43905b : q11EdgeS001G032082F00AtanPositive.lo = N3.frac (8191029856898393109406640435661281953106575191709916065007946837163961579806005312680791995346465797370427464752200935199712915736132668253200162130779831256762889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G032082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_246fad66f7dc48c3 : q11EdgeS001G032082F00AtanPositive.hi = N3.frac (8191029856903271818538399358081628263507173541321250570698063910778341694104963516521285596335888860865292657456236069858426587713040366519081257716311741354194423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G032082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F00AtanPositive_exact : atanP q11EdgeS001G032082F00AtanMagnitude = q11EdgeS001G032082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G032082F00AtanMagnitude q11EdgeS001G032082F00AtanReduced q11EdgeS001G032082F00AtanShifted q11EdgeS001G032082F00AtanPositive
    q11EdgeS001G032082F00AtanReduced_exact q11EdgeS001G032082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F00AtanMagnitude = N3.frac (2076774182841123069147) (91050709150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (91050709150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91050709149999999999 rfl
  have hInt7 : (1 : Int) * 91050709150000000000 < (2076774182841123069147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1985723473691123069146 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G032082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G032082F00AtanShifted.lo = N3.frac (2464452936731968157170622403781997033971989750675619613544802090742816211233689627906881842349134740846536607728752171170239992090566370670059799385) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4608e863c55ffcaf
  have hBridge24 : q11EdgeS001G032082F00AtanShifted.hi = N3.frac (2464452936783125129954816515242399821592999806664100167445112889892851387564232152916726283909714838401815873952025633087404656934418514181854248103) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c9b69f40963943b9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (2464452936783125129954816515242399821592999806664100167445112889892851387564232152916726283909714838401815873952025633087404656934418514181854248103 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8191029856898393109406640435661281953106575191709916065007946837163961579806005312680791995346465797370427464752200935199712915736132668253200162130779831256762889 : Int) * 100000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082F00AtanShifted.hi) = N3.frac (8191029856898393109406640435661281953106575191709916065007946837163961579806005312680791995346465797370427464752200935199712915736132668253200162130779831256762889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (2464452936731968157170622403781997033971989750675619613544802090742816211233689627906881842349134740846536607728752171170239992090566370670059799385 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8191029856903271818538399358081628263507173541321250570698063910778341694104963516521285596335888860865292657456236069858426587713040366519081257716311741354194423 : Int) * 200000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082F00AtanShifted.lo) = N3.frac (8191029856903271818538399358081628263507173541321250570698063910778341694104963516521285596335888860865292657456236069858426587713040366519081257716311741354194423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G032082F00AtanPositive.lo = N3.frac (8191029856898393109406640435661281953106575191709916065007946837163961579806005312680791995346465797370427464752200935199712915736132668253200162130779831256762889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5898a344ab43905b
  have hBridge46 : q11EdgeS001G032082F00AtanPositive.hi = N3.frac (8191029856903271818538399358081628263507173541321250570698063910778341694104963516521285596335888860865292657456236069858426587713040366519081257716311741354194423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_246fad66f7dc48c3
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8191029856898393109406640435661281953106575191709916065007946837163961579806005312680791995346465797370427464752200935199712915736132668253200162130779831256762889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8191029856898393109406640435661281953106575191709916065007946837163961579806005312680791995346465797370427464752200935199712915736132668253200162130779831256762889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082F00AtanShifted.hi) = q11EdgeS001G032082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8191029856903271818538399358081628263507173541321250570698063910778341694104963516521285596335888860865292657456236069858426587713040366519081257716311741354194423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8191029856903271818538399358081628263507173541321250570698063910778341694104963516521285596335888860865292657456236069858426587713040366519081257716311741354194423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082F00AtanShifted.lo) = q11EdgeS001G032082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G032082F00AtanValue_exact : atanI q11EdgeS001G032082F00AtanArgument = q11EdgeS001G032082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G032082F00AtanArgument q11EdgeS001G032082F00AtanMagnitude q11EdgeS001G032082F00AtanPositive q11EdgeS001G032082F00AtanValue
    q11EdgeS001G032082F00AtanMagnitude_exact q11EdgeS001G032082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F00AtanArgument = N3.frac (2076774182841123069147) (91050709150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (91050709150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91050709149999999999 rfl
  have hInt7 : (0 : Int) * 91050709150000000000 ≤ (2076774182841123069147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2076774182841123069147 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G032082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082F00AtanPositive.lo = N3.frac (8191029856898393109406640435661281953106575191709916065007946837163961579806005312680791995346465797370427464752200935199712915736132668253200162130779831256762889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5898a344ab43905b
  have hBridge10 : q11EdgeS001G032082F00AtanPositive.hi = N3.frac (8191029856903271818538399358081628263507173541321250570698063910778341694104963516521285596335888860865292657456236069858426587713040366519081257716311741354194423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_246fad66f7dc48c3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1678934477220 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8191029856898393109406640435661281953106575191709916065007946837163961579806005312680791995346465797370427464752200935199712915736132668253200162130779831256762889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1490799823155209135035553333854995126457991242344372725179273004789161672480801789477082757908337194530828250008890284352059674569610688404748857393967892858404864 rfl
  have hInt13 : (8191029856898393109406640435661281953106575191709916065007946837163961579806005312680791995346465797370427464752200935199712915736132668253200162130779831256762889 : Int) * 1099511627776 < ((1678934477220 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3873395559877927998089143291512481384255418308755161328258941306670374688265060879831357962172801257651728059209087671592972600228726897487807942606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G032082F00AtanPositive.lo) = N3.frac (1678934477220) 1099511627776 := root129_rdn_cert (1678934477220 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1678934477222 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8191029856903271818538399358081628263507173541321250570698063910778341694104963516521285596335888860865292657456236069858426587713040366519081257716311741354194423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1490801859027960450317530158685168641282120982221796517497757887382093117385273007361038740183030190045861852888536026042926602995648952626630363411404597911093247 rfl
  have hInt17 : (8191029856903271818538399358081628263507173541321250570698063910778341694104963516521285596335888860865292657456236069858426587713040366519081257716311741354194423 : Int) * 1099511627776 ≤ (1678934477222 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3873393524005176682807166466682307869431288568877737535940456424077443243360589661947401979898108262136694456329441929902105671802688633265926436588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G032082F00AtanPositive.hi) = N3.frac (1678934477222) 1099511627776 := root129_rup_cert (1678934477222 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G032082F00AtanValue.lo = N3.frac (419733619305) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G032082F00AtanValue.hi = N3.frac (839467238611) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1678934477220 : Int) * 274877906944 = (419733619305 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G032082F00AtanPositive.lo) = q11EdgeS001G032082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1678934477222 : Int) * 549755813888 = (839467238611 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G032082F00AtanPositive.hi) = q11EdgeS001G032082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G032082F00 : EV := ⟨⟨((420997676419 : Rat) / 1099511627776), ((420997676423 : Rat) / 1099511627776)⟩, ⟨((1171149753447 : Rat) / 1099511627776), ((146393719181 : Rat) / 137438953472)⟩, ⟨((419733619305 : Rat) / 274877906944), ((839467238611 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G032082F00AtU_exact : edge q11EdgeS001G032082F00U q11EdgeS001G032082Y = q11EdgeS001G032082F00 := by
  refine q11Edge082_exact q11EdgeS001G032082F00U q11EdgeS001G032082Y q11EdgeS001G032082F00LogArgument q11EdgeS001G032082F00AtanArgument q11EdgeS001G032082F00LogValue q11EdgeS001G032082F00AtanValue q11EdgeS001G032082F00
    q11EdgeS001G032082F00LogArgument_exact q11EdgeS001G032082F00AtanArgument_exact q11EdgeS001G032082F00LogValue_exact q11EdgeS001G032082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F00U = N3.frac (14537419279887861484029) (5015492509685138605000) := rfl
  have hBridge5 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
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
  have hInt17 : 0 < (5015492509685138605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5015492509685138604999 rfl
  have hInt18 : (0 : Int) * 5015492509685138605000 ≤ (14537419279887861484029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14537419279887861484029 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G032082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003098501937027721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003098501937027720 rfl
  have hInt22 : (0 : Int) * 1003098501937027721 ≤ (127470992810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127470992810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G032082F00LogValue.lo = N3.frac (1171149753447) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G032082F00LogValue.hi = N3.frac (146393719181) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1171149753447 : Int) * (1099511627776 : Int) = (1171149753447 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F00LogValue.lo) = N3.frac (1171149753447) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (146393719181 : Int) * (137438953472 : Int) = (146393719181 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F00LogValue.hi) = N3.frac (146393719181) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G032082F00AtanValue.lo = N3.frac (419733619305) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G032082F00AtanValue.hi = N3.frac (839467238611) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1171149753447 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (71638125671 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F00LogValue.lo) - (1 : Rat)) = N3.frac (71638125671) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5514592333422242192819727892480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14537419279887861484029 : Int) * (71638125671 : Int) * (5514592333422242192819727892480000 : Int) = (1041433469304624943780310061408459 : Int) * 5015492509685138605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F00LogValue.lo) - (1 : Rat))) = N3.frac (1041433469304624943780310061408459) (5514592333422242192819727892480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2154137630243063356570206208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (127470992810000000 : Int) * (419733619305 : Int) * (2154137630243063356570206208 : Int) = (417998915379241657789453125 : Int) * 1003098501937027721 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G032082Y * q11EdgeS001G032082F00AtanValue.lo) = N3.frac (417998915379241657789453125) (2154137630243063356570206208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5514592333422242192819727892480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2154137630243063356570206208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5514592333422242192819727892480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1041433469304624943780310061408459 : Int) * 2154137630243063356570206208 + (417998915379241657789453125 : Int) * 5514592333422242192819727892480000) * (5514592333422242192819727892480000 : Int) = (2111510692675483587721310061408459 : Int) * 5514592333422242192819727892480000 * 2154137630243063356570206208 := rfl
  have hBridge57 : ((q11EdgeS001G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F00AtanValue.lo)) = N3.frac (2111510692675483587721310061408459) (5514592333422242192819727892480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((146393719181 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (8954765709 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F00LogValue.hi) - (1 : Rat)) = N3.frac (8954765709) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (689324041677780274102465986560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14537419279887861484029 : Int) * (8954765709 : Int) * (689324041677780274102465986560000 : Int) = (130179183664895295382524740361561 : Int) * 5015492509685138605000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS001G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F00LogValue.hi) - (1 : Rat))) = N3.frac (130179183664895295382524740361561) (689324041677780274102465986560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4308275260486126713140412416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (127470992810000000 : Int) * (839467238611 : Int) * (4308275260486126713140412416 : Int) = (835997830759479182710234375 : Int) * 1003098501937027721 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G032082Y * q11EdgeS001G032082F00AtanValue.hi) = N3.frac (835997830759479182710234375) (4308275260486126713140412416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (689324041677780274102465986560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4308275260486126713140412416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (689324041677780274102465986560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((130179183664895295382524740361561 : Int) * 4308275260486126713140412416 + (835997830759479182710234375 : Int) * 689324041677780274102465986560000) * (689324041677780274102465986560000 : Int) = (263938836586411964616162240361561 : Int) * 689324041677780274102465986560000 * 4308275260486126713140412416 := rfl
  have hBridge77 : ((q11EdgeS001G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F00AtanValue.hi)) = N3.frac (263938836586411964616162240361561) (689324041677780274102465986560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5514592333422242192819727892480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (420997676419 : Int) * 5514592333422242192819727892480000 ≤ (2111510692675483587721310061408459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1254962473261303784497410876637184 rfl
  have hInt80 : (2111510692675483587721310061408459 : Int) * 1099511627776 < ((420997676419 : Int)+1) * 5514592333422242192819727892480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4259629860160938408322317015842815 rfl
  have hBridge81 : (rdn ((q11EdgeS001G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F00AtanValue.lo))) = N3.frac (420997676419) 1099511627776 := root129_rdn_cert (420997676419 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (689324041677780274102465986560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((420997676423 : Int)-1) * 689324041677780274102465986560000 < (263938836586411964616162240361561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 262100674634218055999021001998335 rfl
  have hInt84 : (263938836586411964616162240361561 : Int) * 1099511627776 ≤ (420997676423 : Int) * 689324041677780274102465986560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 427223367043562218103444984561664 rfl
  have hBridge85 : (rup ((q11EdgeS001G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F00AtanValue.hi))) = N3.frac (420997676423) 1099511627776 := root129_rup_cert (420997676423 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G032082F00.g.lo = N3.frac (420997676419) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (420997676419 : Int) * 1099511627776 = (420997676419 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F00AtanValue.lo))) = q11EdgeS001G032082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G032082F00.g.hi = N3.frac (420997676423) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (420997676423 : Int) * 1099511627776 = (420997676423 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F00AtanValue.hi))) = q11EdgeS001G032082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G032082F00.l.lo = N3.frac (1171149753447) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1171149753447 : Int) * 1099511627776 = (1171149753447 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F00LogValue.lo) = q11EdgeS001G032082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G032082F00.l.hi = N3.frac (146393719181) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (146393719181 : Int) * 137438953472 = (146393719181 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F00LogValue.hi) = q11EdgeS001G032082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G032082F00.a.lo = N3.frac (419733619305) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (419733619305 : Int) * 274877906944 = (419733619305 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G032082F00AtanValue.lo = q11EdgeS001G032082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G032082F00.a.hi = N3.frac (839467238611) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (839467238611 : Int) * 549755813888 = (839467238611 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G032082F00AtanValue.hi = q11EdgeS001G032082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G032082F00_exact : edge (q11EdgeS001G032082X + frequencyEdge 0) q11EdgeS001G032082Y = q11EdgeS001G032082F00 := by
  rw [q11EdgeS001G032082F00U_exact]
  exact q11EdgeS001G032082F00AtU_exact

end Li2Lean.P0.Q11Data
end
