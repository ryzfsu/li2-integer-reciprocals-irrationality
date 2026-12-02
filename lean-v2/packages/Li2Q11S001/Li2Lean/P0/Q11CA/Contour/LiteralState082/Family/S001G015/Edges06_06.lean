/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G015.Coordinates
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
def q11EdgeS001G015082P06U : Rat := ((7021566403388240970441 : Rat) / 5009071115120639045000)
def q11EdgeS001G015082P06LogArgument : Rat := ((49540243931211193997206514438574969435734481 : Rat) / 25090793436335922336315924129178512025000000)
def q11EdgeS001G015082P06AtanArgument : Rat := ((2340522134462746990147 : Rat) / 162565943550000000000)
theorem q11EdgeS001G015082P06U_exact : q11EdgeS001G015082X - pinnedEdge 6 = q11EdgeS001G015082P06U := by
  have hBridge1 : q11EdgeS001G015082X = N3.frac (12030637518508880015441) (5009071115120639045000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030637518508880015441 : Int) * 32 - (32 : Int) * 5009071115120639045000) * (5009071115120639045000 : Int) = (7021566403388240970441 : Int) * 5009071115120639045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G015082X - pinnedEdge 6) = N3.frac (7021566403388240970441) (5009071115120639045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G015082P06U = N3.frac (7021566403388240970441) (5009071115120639045000) := rfl
  have hInt9 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7021566403388240970441 : Int) * 5009071115120639045000 = (7021566403388240970441 : Int) * 5009071115120639045000 := rfl
  have hBridge12 : (q11EdgeS001G015082X - pinnedEdge 6) = q11EdgeS001G015082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G015082P06LogArgument_exact : q11EdgeS001G015082P06U ^ 2 + q11EdgeS001G015082Y ^ 2 = q11EdgeS001G015082P06LogArgument := by
  have hBridge1 : q11EdgeS001G015082P06U = N3.frac (7021566403388240970441) (5009071115120639045000) := rfl
  have hInt2 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7021566403388240970441 : Int) * (7021566403388240970441 : Int) * (25090793436335922336315924129178512025000000 : Int) = (49302394757190477917784014438574969435734481 : Int) * 5009071115120639045000 * 5009071115120639045000 := rfl
  have hBridge6 : (q11EdgeS001G015082P06U * q11EdgeS001G015082P06U) = N3.frac (49302394757190477917784014438574969435734481) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P06U ^ 2) = (q11EdgeS001G015082P06U * q11EdgeS001G015082P06U) := pow_two q11EdgeS001G015082P06U
  have hBridge8 : (q11EdgeS001G015082P06U ^ 2) = N3.frac (49302394757190477917784014438574969435734481) (25090793436335922336315924129178512025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt10 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003631737453436893452636965167140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97539566130000000 : Int) * (97539566130000000 : Int) * (1003631737453436893452636965167140481 : Int) = (9513966960828643176900000000000000 : Int) * 1001814223024127809 * 1001814223024127809 := rfl
  have hBridge14 : (q11EdgeS001G015082Y * q11EdgeS001G015082Y) = N3.frac (9513966960828643176900000000000000) (1003631737453436893452636965167140481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G015082Y ^ 2) = (q11EdgeS001G015082Y * q11EdgeS001G015082Y) := pow_two q11EdgeS001G015082Y
  have hBridge16 : (q11EdgeS001G015082Y ^ 2) = N3.frac (9513966960828643176900000000000000) (1003631737453436893452636965167140481) := hBridge15.trans hBridge14
  have hInt17 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003631737453436893452636965167140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((49302394757190477917784014438574969435734481 : Int) * 1003631737453436893452636965167140481 + (9513966960828643176900000000000000 : Int) * 25090793436335922336315924129178512025000000) * (25090793436335922336315924129178512025000000 : Int) = (49540243931211193997206514438574969435734481 : Int) * 25090793436335922336315924129178512025000000 * 1003631737453436893452636965167140481 := rfl
  have hBridge21 : ((q11EdgeS001G015082P06U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = N3.frac (49540243931211193997206514438574969435734481) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G015082P06LogArgument = N3.frac (49540243931211193997206514438574969435734481) (25090793436335922336315924129178512025000000) := rfl
  have hInt23 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49540243931211193997206514438574969435734481 : Int) * 25090793436335922336315924129178512025000000 = (49540243931211193997206514438574969435734481 : Int) * 25090793436335922336315924129178512025000000 := rfl
  have hBridge26 : ((q11EdgeS001G015082P06U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = q11EdgeS001G015082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G015082P06AtanArgument_exact : q11EdgeS001G015082P06U / q11EdgeS001G015082Y = q11EdgeS001G015082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G015082P06U = N3.frac (7021566403388240970441) (5009071115120639045000) := rfl
  have hBridge2 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (162565943550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (97539566130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7021566403388240970441 : Int) * 1001814223024127809 * (162565943550000000000 : Int) = (2340522134462746990147 : Int) * 5009071115120639045000 * (97539566130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G015082P06U / q11EdgeS001G015082Y) = N3.frac (2340522134462746990147) (162565943550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G015082P06AtanArgument = N3.frac (2340522134462746990147) (162565943550000000000) := rfl
  have hInt10 : (162565943550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (162565943550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2340522134462746990147 : Int) * 162565943550000000000 = (2340522134462746990147 : Int) * 162565943550000000000 := rfl
  have hBridge13 : (q11EdgeS001G015082P06U / q11EdgeS001G015082Y) = q11EdgeS001G015082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G015082P06LogK : Int := 1
def q11EdgeS001G015082P06LogDown : Rat := ((542729690707 : Rat) / 549755813888)
def q11EdgeS001G015082P06LogUp : Rat := ((1085459381415 : Rat) / 1099511627776)
def q11EdgeS001G015082P06LogY : Rat := ((-7026123181 : Rat) / 1092485504595)
theorem q11EdgeS001G015082P06LogK_exact : logRed q11EdgeS001G015082P06LogArgument = q11EdgeS001G015082P06LogK := by
  have hBridge1 : q11EdgeS001G015082P06LogArgument = N3.frac (49540243931211193997206514438574969435734481) (25090793436335922336315924129178512025000000) := rfl
  have hInt2 : (25090793436335922336315924129178512025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11413061457095448423147357550281136677103921 : Int) * 49540243931211193997206514438574969435734481 + (-22534394937371934654000205227079636636197704 : Int) * 25090793436335922336315924129178512025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G015082P06LogArgument.num = (49540243931211193997206514438574969435734481 : Int) ∧ q11EdgeS001G015082P06LogArgument.den = (25090793436335922336315924129178512025000000 : Nat) := N3.canonical hInt2 (11413061457095448423147357550281136677103921) (-22534394937371934654000205227079636636197704) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49540243931211193997206514438574969435734481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49540243931211193997206514438574969435734481 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49540243931211193997206514438574969435734481 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25090793436335922336315924129178512025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25090793436335922336315924129178512025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25090793436335922336315924129178512025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50181586872671844672631848258357024050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49540243931211193997206514438574969435734481 : Int) * 1 * (50181586872671844672631848258357024050000000 : Int) = (49540243931211193997206514438574969435734481 : Int) * 25090793436335922336315924129178512025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G015082P06LogArgument / pow2z (1 : Int)) = N3.frac (49540243931211193997206514438574969435734481) (50181586872671844672631848258357024050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50181586872671844672631848258357024050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50181586872671844672631848258357024049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49540243931211193997206514438574969435734481 : Int) * 3 ≤ (4 : Int) * 50181586872671844672631848258357024050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52105615697053796698907849717703187892796557 rfl
  have hBridge42 : (q11EdgeS001G015082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50181586872671844672631848258357024050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50181586872671844672631848258357024049999999 rfl
  have hInt45 : (2 : Int) * 50181586872671844672631848258357024050000000 ≤ (49540243931211193997206514438574969435734481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48257558048289892646355846799010860207203443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G015082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G015082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G015082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49540243931211193997206514438574969435734481 : Int) - (Nat.log2 25090793436335922336315924129178512025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G015082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G015082P06LogDown_exact : rdn (q11EdgeS001G015082P06LogArgument / pow2z q11EdgeS001G015082P06LogK) = q11EdgeS001G015082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G015082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G015082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P06LogArgument = N3.frac (49540243931211193997206514438574969435734481) (25090793436335922336315924129178512025000000) := rfl
  have hInt10 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50181586872671844672631848258357024050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49540243931211193997206514438574969435734481 : Int) * 1 * (50181586872671844672631848258357024050000000 : Int) = (49540243931211193997206514438574969435734481 : Int) * 25090793436335922336315924129178512025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P06LogArgument / pow2z q11EdgeS001G015082P06LogK) = N3.frac (49540243931211193997206514438574969435734481) (50181586872671844672631848258357024050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50181586872671844672631848258357024050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1085459381414 : Int) * 50181586872671844672631848258357024050000000 ≤ (49540243931211193997206514438574969435734481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42841983331797341317082828818946419740544256 rfl
  have hInt18 : (49540243931211193997206514438574969435734481 : Int) * 1099511627776 < ((1085459381414 : Int)+1) * 50181586872671844672631848258357024050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7339603540874503355549019439410604309455743 rfl
  have hBridge19 : (rdn (q11EdgeS001G015082P06LogArgument / pow2z q11EdgeS001G015082P06LogK)) = N3.frac (1085459381414) 1099511627776 := root129_rdn_cert (1085459381414 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082P06LogDown = N3.frac (542729690707) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085459381414 : Int) * 549755813888 = (542729690707 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G015082P06LogArgument / pow2z q11EdgeS001G015082P06LogK)) = q11EdgeS001G015082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082P06LogUp_exact : rup (q11EdgeS001G015082P06LogArgument / pow2z q11EdgeS001G015082P06LogK) = q11EdgeS001G015082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G015082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G015082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P06LogArgument = N3.frac (49540243931211193997206514438574969435734481) (25090793436335922336315924129178512025000000) := rfl
  have hInt10 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50181586872671844672631848258357024050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49540243931211193997206514438574969435734481 : Int) * 1 * (50181586872671844672631848258357024050000000 : Int) = (49540243931211193997206514438574969435734481 : Int) * 25090793436335922336315924129178512025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P06LogArgument / pow2z q11EdgeS001G015082P06LogK) = N3.frac (49540243931211193997206514438574969435734481) (50181586872671844672631848258357024050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50181586872671844672631848258357024050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1085459381415 : Int)-1) * 50181586872671844672631848258357024050000000 < (49540243931211193997206514438574969435734481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42841983331797341317082828818946419740544255 rfl
  have hInt18 : (49540243931211193997206514438574969435734481 : Int) * 1099511627776 ≤ (1085459381415 : Int) * 50181586872671844672631848258357024050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7339603540874503355549019439410604309455744 rfl
  have hBridge19 : (rup (q11EdgeS001G015082P06LogArgument / pow2z q11EdgeS001G015082P06LogK)) = N3.frac (1085459381415) 1099511627776 := root129_rup_cert (1085459381415 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082P06LogUp = N3.frac (1085459381415) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085459381415 : Int) * 1099511627776 = (1085459381415 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G015082P06LogArgument / pow2z q11EdgeS001G015082P06LogK)) = q11EdgeS001G015082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082P06LogY_exact : logCoordinate q11EdgeS001G015082P06LogDown = q11EdgeS001G015082P06LogY := by
  have hBridge1 : q11EdgeS001G015082P06LogDown = N3.frac (542729690707) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((542729690707 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-7026123181 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G015082P06LogDown - (1 : Rat)) = N3.frac (-7026123181) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((542729690707 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1092485504595 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G015082P06LogDown + (1 : Rat)) = N3.frac (1092485504595) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-7026123181 : Int) * 549755813888 * (1092485504595 : Int) = (-7026123181 : Int) * 549755813888 * (1092485504595 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G015082P06LogDown - (1 : Rat)) / (q11EdgeS001G015082P06LogDown + (1 : Rat))) = N3.frac (-7026123181) (1092485504595) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G015082P06LogDown = ((q11EdgeS001G015082P06LogDown - (1 : Rat)) / (q11EdgeS001G015082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G015082P06LogDown = N3.frac (-7026123181) (1092485504595) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G015082P06LogY = N3.frac (-7026123181) (1092485504595) := rfl
  have hInt23 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-7026123181 : Int) * 1092485504595 = (-7026123181 : Int) * 1092485504595 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G015082P06LogDown = q11EdgeS001G015082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G015082P06LogH0 : Rat := ((29900455362318077723909934601579553628412369399024757635782229860140378628086714053783656704623800553386391376250744236 : Rat) / 29900043111534053592992665162003013458710481844388003716496878928691971182975806753985604184311728166478638565634765625)
def q11EdgeS001G015082P06LogH1 : Rat := ((8350836316756442948608397728933395484304567195271411974947093601530304472185522656780928793851 : Rat) / 25051887216177814893709444742372781045207760950031288156546485736045434576340407690549594140625)
def q11EdgeS001G015082P06LogH2 : Rat := ((4198091575957135286519725207485582747865898800883310088639666021118816 : Rat) / 20989837732039774707600114316573710868143557876427342266590107162515625)
def q11EdgeS001G015082P06LogH3 : Rat := ((17586996863294479453102058834462389930832766917 : Rat) / 123105017578474257424953808742109998984507554375)
def q11EdgeS001G015082P06LogH4 : Rat := ((14735369980824579907164 : Rat) / 132613841972243529568225)
def q11EdgeS001G015082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082P06LogP1 : Rat := ((49366406954585558761 : Rat) / 1193524577750191766114025)
def q11EdgeS001G015082P06LogP2 : Rat := ((2437042135605753422298354927050583855121 : Rat) / 1424500917693773550203036929730129988249301700625)
def q11EdgeS001G015082P06LogP3 : Rat := ((120308013831785908122388906291942640018627448177965256265081 : Rat) / 1700176856295221751315609259642470580319628187990614723593798680163765625)
def q11EdgeS001G015082P06LogP4 : Rat := ((5939174370717851452490016205440417382713143783840355161930567788732902317924641 : Rat) / 2029202864510403006390465024132195264661828636952534340680265344619680200683573022934517125390625)
def q11EdgeS001G015082P06LogP5 : Rat := ((293195698959102051502022636396928617568760232939722753184239387941292369478594664351571494875329801 : Rat) / 2421903492034258341032405878122244090155549029395428301036247193224049665821040347072833938929249981484769723816416015625)
def q11EdgeS001G015082P06LogP6 : Rat := ((14474018192149189387078137209440832974550590762063195259932716407103791393105534493003355053120573524071952121739936561 : Rat) / 2890601342681903114036328712016702068267178657641682552169844340517746767548999676621405676224843265923917699112329181056823773935569179931640625)
theorem q11EdgeS001G015082P06LogH6_exact : hsum (q11EdgeS001G015082P06LogY ^ 2) 6 0 = q11EdgeS001G015082P06LogH6 := by
  have hBridge1 : q11EdgeS001G015082P06LogY = N3.frac (-7026123181) (1092485504595) := rfl
  have hInt2 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7026123181 : Int) * (-7026123181 : Int) * (1193524577750191766114025 : Int) = (49366406954585558761 : Int) * 1092485504595 * 1092485504595 := rfl
  have hBridge6 : (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) = N3.frac (49366406954585558761) (1193524577750191766114025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P06LogY ^ 2) = (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) := pow_two q11EdgeS001G015082P06LogY
  have hBridge8 : (q11EdgeS001G015082P06LogY ^ 2) = N3.frac (49366406954585558761) (1193524577750191766114025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G015082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G015082P06LogH5_exact : hsum (q11EdgeS001G015082P06LogY ^ 2) 5 1 = q11EdgeS001G015082P06LogH5 := by
  have hBridge1 : q11EdgeS001G015082P06LogY = N3.frac (-7026123181) (1092485504595) := rfl
  have hInt2 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7026123181 : Int) * (-7026123181 : Int) * (1193524577750191766114025 : Int) = (49366406954585558761 : Int) * 1092485504595 * 1092485504595 := rfl
  have hBridge6 : (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) = N3.frac (49366406954585558761) (1193524577750191766114025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P06LogY ^ 2) = (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) := pow_two q11EdgeS001G015082P06LogY
  have hBridge8 : (q11EdgeS001G015082P06LogY ^ 2) = N3.frac (49366406954585558761) (1193524577750191766114025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49366406954585558761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1193524577750191766114025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G015082P06LogY ^ 2) * q11EdgeS001G015082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082P06LogY ^ 2) * q11EdgeS001G015082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082P06LogY ^ 2) * q11EdgeS001G015082P06LogH6)) = q11EdgeS001G015082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P06LogY ^ 2) 5 0 q11EdgeS001G015082P06LogH6 q11EdgeS001G015082P06LogH5 q11EdgeS001G015082P06LogH6_exact hBridge32
theorem q11EdgeS001G015082P06LogH4_exact : hsum (q11EdgeS001G015082P06LogY ^ 2) 4 2 = q11EdgeS001G015082P06LogH4 := by
  have hBridge1 : q11EdgeS001G015082P06LogY = N3.frac (-7026123181) (1092485504595) := rfl
  have hInt2 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7026123181 : Int) * (-7026123181 : Int) * (1193524577750191766114025 : Int) = (49366406954585558761 : Int) * 1092485504595 * 1092485504595 := rfl
  have hBridge6 : (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) = N3.frac (49366406954585558761) (1193524577750191766114025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P06LogY ^ 2) = (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) := pow_two q11EdgeS001G015082P06LogY
  have hBridge8 : (q11EdgeS001G015082P06LogY ^ 2) = N3.frac (49366406954585558761) (1193524577750191766114025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P06LogH4 = N3.frac (14735369980824579907164) (132613841972243529568225) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49366406954585558761 : Int) * (1 : Int) * (1193524577750191766114025 : Int) = (4487855177689596251 : Int) * 1193524577750191766114025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G015082P06LogY ^ 2) * q11EdgeS001G015082P06LogH5) = N3.frac (4487855177689596251) (1193524577750191766114025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (132613841972243529568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1193524577750191766114025 + (4487855177689596251 : Int) * 9) * (132613841972243529568225 : Int) = (14735369980824579907164 : Int) * 9 * 1193524577750191766114025 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082P06LogY ^ 2) * q11EdgeS001G015082P06LogH5)) = N3.frac (14735369980824579907164) (132613841972243529568225) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (132613841972243529568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (132613841972243529568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14735369980824579907164 : Int) * 132613841972243529568225 = (14735369980824579907164 : Int) * 132613841972243529568225 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082P06LogY ^ 2) * q11EdgeS001G015082P06LogH5)) = q11EdgeS001G015082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P06LogY ^ 2) 4 1 q11EdgeS001G015082P06LogH5 q11EdgeS001G015082P06LogH4 q11EdgeS001G015082P06LogH5_exact hBridge32
theorem q11EdgeS001G015082P06LogH3_exact : hsum (q11EdgeS001G015082P06LogY ^ 2) 3 3 = q11EdgeS001G015082P06LogH3 := by
  have hBridge1 : q11EdgeS001G015082P06LogY = N3.frac (-7026123181) (1092485504595) := rfl
  have hInt2 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7026123181 : Int) * (-7026123181 : Int) * (1193524577750191766114025 : Int) = (49366406954585558761 : Int) * 1092485504595 * 1092485504595 := rfl
  have hBridge6 : (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) = N3.frac (49366406954585558761) (1193524577750191766114025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P06LogY ^ 2) = (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) := pow_two q11EdgeS001G015082P06LogY
  have hBridge8 : (q11EdgeS001G015082P06LogY ^ 2) = N3.frac (49366406954585558761) (1193524577750191766114025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P06LogH3 = N3.frac (17586996863294479453102058834462389930832766917) (123105017578474257424953808742109998984507554375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P06LogH4 = N3.frac (14735369980824579907164) (132613841972243529568225) := rfl
  have hInt19 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (132613841972243529568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17586431082639179632136258391729999854929650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49366406954585558761 : Int) * (14735369980824579907164 : Int) * (17586431082639179632136258391729999854929650625 : Int) = (80825807899974423685777533198582271873756 : Int) * 1193524577750191766114025 * 132613841972243529568225 := rfl
  have hBridge23 : ((q11EdgeS001G015082P06LogY ^ 2) * q11EdgeS001G015082P06LogH4) = N3.frac (80825807899974423685777533198582271873756) (17586431082639179632136258391729999854929650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17586431082639179632136258391729999854929650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123105017578474257424953808742109998984507554375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17586431082639179632136258391729999854929650625 + (80825807899974423685777533198582271873756 : Int) * 7) * (123105017578474257424953808742109998984507554375 : Int) = (17586996863294479453102058834462389930832766917 : Int) * 7 * 17586431082639179632136258391729999854929650625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082P06LogY ^ 2) * q11EdgeS001G015082P06LogH4)) = N3.frac (17586996863294479453102058834462389930832766917) (123105017578474257424953808742109998984507554375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123105017578474257424953808742109998984507554375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123105017578474257424953808742109998984507554375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17586996863294479453102058834462389930832766917 : Int) * 123105017578474257424953808742109998984507554375 = (17586996863294479453102058834462389930832766917 : Int) * 123105017578474257424953808742109998984507554375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082P06LogY ^ 2) * q11EdgeS001G015082P06LogH4)) = q11EdgeS001G015082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P06LogY ^ 2) 3 2 q11EdgeS001G015082P06LogH4 q11EdgeS001G015082P06LogH3 q11EdgeS001G015082P06LogH4_exact hBridge32
theorem q11EdgeS001G015082P06LogH2_exact : hsum (q11EdgeS001G015082P06LogY ^ 2) 2 4 = q11EdgeS001G015082P06LogH2 := by
  have hBridge1 : q11EdgeS001G015082P06LogY = N3.frac (-7026123181) (1092485504595) := rfl
  have hInt2 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7026123181 : Int) * (-7026123181 : Int) * (1193524577750191766114025 : Int) = (49366406954585558761 : Int) * 1092485504595 * 1092485504595 := rfl
  have hBridge6 : (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) = N3.frac (49366406954585558761) (1193524577750191766114025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P06LogY ^ 2) = (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) := pow_two q11EdgeS001G015082P06LogY
  have hBridge8 : (q11EdgeS001G015082P06LogY ^ 2) = N3.frac (49366406954585558761) (1193524577750191766114025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P06LogH2 = N3.frac (4198091575957135286519725207485582747865898800883310088639666021118816) (20989837732039774707600114316573710868143557876427342266590107162515625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P06LogH3 = N3.frac (17586996863294479453102058834462389930832766917) (123105017578474257424953808742109998984507554375) := rfl
  have hInt19 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123105017578474257424953808742109998984507554375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20989837732039774707600114316573710868143557876427342266590107162515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49366406954585558761 : Int) * (17586996863294479453102058834462389930832766917 : Int) * (20989837732039774707600114316573710868143557876427342266590107162515625 : Int) = (124029549180344999702344170840574237187225597841635321644588615691 : Int) * 1193524577750191766114025 * 123105017578474257424953808742109998984507554375 := rfl
  have hBridge23 : ((q11EdgeS001G015082P06LogY ^ 2) * q11EdgeS001G015082P06LogH3) = N3.frac (124029549180344999702344170840574237187225597841635321644588615691) (20989837732039774707600114316573710868143557876427342266590107162515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20989837732039774707600114316573710868143557876427342266590107162515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20989837732039774707600114316573710868143557876427342266590107162515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20989837732039774707600114316573710868143557876427342266590107162515625 + (124029549180344999702344170840574237187225597841635321644588615691 : Int) * 5) * (20989837732039774707600114316573710868143557876427342266590107162515625 : Int) = (4198091575957135286519725207485582747865898800883310088639666021118816 : Int) * 5 * 20989837732039774707600114316573710868143557876427342266590107162515625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082P06LogY ^ 2) * q11EdgeS001G015082P06LogH3)) = N3.frac (4198091575957135286519725207485582747865898800883310088639666021118816) (20989837732039774707600114316573710868143557876427342266590107162515625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20989837732039774707600114316573710868143557876427342266590107162515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20989837732039774707600114316573710868143557876427342266590107162515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4198091575957135286519725207485582747865898800883310088639666021118816 : Int) * 20989837732039774707600114316573710868143557876427342266590107162515625 = (4198091575957135286519725207485582747865898800883310088639666021118816 : Int) * 20989837732039774707600114316573710868143557876427342266590107162515625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082P06LogY ^ 2) * q11EdgeS001G015082P06LogH3)) = q11EdgeS001G015082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P06LogY ^ 2) 2 3 q11EdgeS001G015082P06LogH3 q11EdgeS001G015082P06LogH2 q11EdgeS001G015082P06LogH3_exact hBridge32
theorem q11EdgeS001G015082P06LogH1_exact : hsum (q11EdgeS001G015082P06LogY ^ 2) 1 5 = q11EdgeS001G015082P06LogH1 := by
  have hBridge1 : q11EdgeS001G015082P06LogY = N3.frac (-7026123181) (1092485504595) := rfl
  have hInt2 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7026123181 : Int) * (-7026123181 : Int) * (1193524577750191766114025 : Int) = (49366406954585558761 : Int) * 1092485504595 * 1092485504595 := rfl
  have hBridge6 : (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) = N3.frac (49366406954585558761) (1193524577750191766114025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P06LogY ^ 2) = (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) := pow_two q11EdgeS001G015082P06LogY
  have hBridge8 : (q11EdgeS001G015082P06LogY ^ 2) = N3.frac (49366406954585558761) (1193524577750191766114025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P06LogH1 = N3.frac (8350836316756442948608397728933395484304567195271411974947093601530304472185522656780928793851) (25051887216177814893709444742372781045207760950031288156546485736045434576340407690549594140625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P06LogH2 = N3.frac (4198091575957135286519725207485582747865898800883310088639666021118816) (20989837732039774707600114316573710868143557876427342266590107162515625) := rfl
  have hInt19 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20989837732039774707600114316573710868143557876427342266590107162515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25051887216177814893709444742372781045207760950031288156546485736045434576340407690549594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49366406954585558761 : Int) * (4198091575957135286519725207485582747865898800883310088639666021118816 : Int) * (25051887216177814893709444742372781045207760950031288156546485736045434576340407690549594140625 : Int) = (207244697171317371916148142468469235313545260982589431598356181826280072053426597730746976 : Int) * 1193524577750191766114025 * 20989837732039774707600114316573710868143557876427342266590107162515625 := rfl
  have hBridge23 : ((q11EdgeS001G015082P06LogY ^ 2) * q11EdgeS001G015082P06LogH2) = N3.frac (207244697171317371916148142468469235313545260982589431598356181826280072053426597730746976) (25051887216177814893709444742372781045207760950031288156546485736045434576340407690549594140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25051887216177814893709444742372781045207760950031288156546485736045434576340407690549594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25051887216177814893709444742372781045207760950031288156546485736045434576340407690549594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25051887216177814893709444742372781045207760950031288156546485736045434576340407690549594140625 + (207244697171317371916148142468469235313545260982589431598356181826280072053426597730746976 : Int) * 3) * (25051887216177814893709444742372781045207760950031288156546485736045434576340407690549594140625 : Int) = (8350836316756442948608397728933395484304567195271411974947093601530304472185522656780928793851 : Int) * 3 * 25051887216177814893709444742372781045207760950031288156546485736045434576340407690549594140625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082P06LogY ^ 2) * q11EdgeS001G015082P06LogH2)) = N3.frac (8350836316756442948608397728933395484304567195271411974947093601530304472185522656780928793851) (25051887216177814893709444742372781045207760950031288156546485736045434576340407690549594140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25051887216177814893709444742372781045207760950031288156546485736045434576340407690549594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25051887216177814893709444742372781045207760950031288156546485736045434576340407690549594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8350836316756442948608397728933395484304567195271411974947093601530304472185522656780928793851 : Int) * 25051887216177814893709444742372781045207760950031288156546485736045434576340407690549594140625 = (8350836316756442948608397728933395484304567195271411974947093601530304472185522656780928793851 : Int) * 25051887216177814893709444742372781045207760950031288156546485736045434576340407690549594140625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082P06LogY ^ 2) * q11EdgeS001G015082P06LogH2)) = q11EdgeS001G015082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P06LogY ^ 2) 1 4 q11EdgeS001G015082P06LogH2 q11EdgeS001G015082P06LogH1 q11EdgeS001G015082P06LogH2_exact hBridge32
theorem q11EdgeS001G015082P06LogH0_exact : hsum (q11EdgeS001G015082P06LogY ^ 2) 0 6 = q11EdgeS001G015082P06LogH0 := by
  have hBridge1 : q11EdgeS001G015082P06LogY = N3.frac (-7026123181) (1092485504595) := rfl
  have hInt2 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7026123181 : Int) * (-7026123181 : Int) * (1193524577750191766114025 : Int) = (49366406954585558761 : Int) * 1092485504595 * 1092485504595 := rfl
  have hBridge6 : (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) = N3.frac (49366406954585558761) (1193524577750191766114025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P06LogY ^ 2) = (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) := pow_two q11EdgeS001G015082P06LogY
  have hBridge8 : (q11EdgeS001G015082P06LogY ^ 2) = N3.frac (49366406954585558761) (1193524577750191766114025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P06LogH0 = N3.frac (29900455362318077723909934601579553628412369399024757635782229860140378628086714053783656704623800553386391376250744236) (29900043111534053592992665162003013458710481844388003716496878928691971182975806753985604184311728166478638565634765625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P06LogH1 = N3.frac (8350836316756442948608397728933395484304567195271411974947093601530304472185522656780928793851) (25051887216177814893709444742372781045207760950031288156546485736045434576340407690549594140625) := rfl
  have hInt19 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25051887216177814893709444742372781045207760950031288156546485736045434576340407690549594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29900043111534053592992665162003013458710481844388003716496878928691971182975806753985604184311728166478638565634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49366406954585558761 : Int) * (8350836316756442948608397728933395484304567195271411974947093601530304472185522656780928793851 : Int) * (29900043111534053592992665162003013458710481844388003716496878928691971182975806753985604184311728166478638565634765625 : Int) = (412250784024130917269439576540169701887554636753919285350931448407445110907299798052520312072386907752810615978611 : Int) * 1193524577750191766114025 * 25051887216177814893709444742372781045207760950031288156546485736045434576340407690549594140625 := rfl
  have hBridge23 : ((q11EdgeS001G015082P06LogY ^ 2) * q11EdgeS001G015082P06LogH1) = N3.frac (412250784024130917269439576540169701887554636753919285350931448407445110907299798052520312072386907752810615978611) (29900043111534053592992665162003013458710481844388003716496878928691971182975806753985604184311728166478638565634765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29900043111534053592992665162003013458710481844388003716496878928691971182975806753985604184311728166478638565634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29900043111534053592992665162003013458710481844388003716496878928691971182975806753985604184311728166478638565634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29900043111534053592992665162003013458710481844388003716496878928691971182975806753985604184311728166478638565634765625 + (412250784024130917269439576540169701887554636753919285350931448407445110907299798052520312072386907752810615978611 : Int) * 1) * (29900043111534053592992665162003013458710481844388003716496878928691971182975806753985604184311728166478638565634765625 : Int) = (29900455362318077723909934601579553628412369399024757635782229860140378628086714053783656704623800553386391376250744236 : Int) * 1 * 29900043111534053592992665162003013458710481844388003716496878928691971182975806753985604184311728166478638565634765625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082P06LogY ^ 2) * q11EdgeS001G015082P06LogH1)) = N3.frac (29900455362318077723909934601579553628412369399024757635782229860140378628086714053783656704623800553386391376250744236) (29900043111534053592992665162003013458710481844388003716496878928691971182975806753985604184311728166478638565634765625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29900043111534053592992665162003013458710481844388003716496878928691971182975806753985604184311728166478638565634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29900043111534053592992665162003013458710481844388003716496878928691971182975806753985604184311728166478638565634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29900455362318077723909934601579553628412369399024757635782229860140378628086714053783656704623800553386391376250744236 : Int) * 29900043111534053592992665162003013458710481844388003716496878928691971182975806753985604184311728166478638565634765625 = (29900455362318077723909934601579553628412369399024757635782229860140378628086714053783656704623800553386391376250744236 : Int) * 29900043111534053592992665162003013458710481844388003716496878928691971182975806753985604184311728166478638565634765625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082P06LogY ^ 2) * q11EdgeS001G015082P06LogH1)) = q11EdgeS001G015082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P06LogY ^ 2) 0 5 q11EdgeS001G015082P06LogH1 q11EdgeS001G015082P06LogH0 q11EdgeS001G015082P06LogH1_exact hBridge32
theorem q11EdgeS001G015082P06LogP0_exact : (q11EdgeS001G015082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G015082P06LogP0 := by
  have hBridge1 : q11EdgeS001G015082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G015082P06LogP1_exact : (q11EdgeS001G015082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G015082P06LogP1 := by
  have hBridge1 : q11EdgeS001G015082P06LogP1 = N3.frac (49366406954585558761) (1193524577750191766114025) := rfl
  have hBridge2 : q11EdgeS001G015082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082P06LogY = N3.frac (-7026123181) (1092485504595) := rfl
  have hInt4 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7026123181 : Int) * (-7026123181 : Int) * (1193524577750191766114025 : Int) = (49366406954585558761 : Int) * 1092485504595 * 1092485504595 := rfl
  have hBridge8 : (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) = N3.frac (49366406954585558761) (1193524577750191766114025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P06LogY ^ 2) = (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) := pow_two q11EdgeS001G015082P06LogY
  have hBridge10 : (q11EdgeS001G015082P06LogY ^ 2) = N3.frac (49366406954585558761) (1193524577750191766114025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (49366406954585558761 : Int) * (1193524577750191766114025 : Int) = (49366406954585558761 : Int) * 1 * 1193524577750191766114025 := rfl
  have hBridge15 : (q11EdgeS001G015082P06LogP0 * (q11EdgeS001G015082P06LogY ^ 2)) = N3.frac (49366406954585558761) (1193524577750191766114025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49366406954585558761 : Int) * 1193524577750191766114025 = (49366406954585558761 : Int) * 1193524577750191766114025 := rfl
  have hBridge19 : (q11EdgeS001G015082P06LogP0 * (q11EdgeS001G015082P06LogY ^ 2)) = q11EdgeS001G015082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P06LogY ^ 2) 0 q11EdgeS001G015082P06LogP0 q11EdgeS001G015082P06LogP1 q11EdgeS001G015082P06LogP0_exact hBridge19
theorem q11EdgeS001G015082P06LogP2_exact : (q11EdgeS001G015082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G015082P06LogP2 := by
  have hBridge1 : q11EdgeS001G015082P06LogP2 = N3.frac (2437042135605753422298354927050583855121) (1424500917693773550203036929730129988249301700625) := rfl
  have hBridge2 : q11EdgeS001G015082P06LogP1 = N3.frac (49366406954585558761) (1193524577750191766114025) := rfl
  have hBridge3 : q11EdgeS001G015082P06LogY = N3.frac (-7026123181) (1092485504595) := rfl
  have hInt4 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7026123181 : Int) * (-7026123181 : Int) * (1193524577750191766114025 : Int) = (49366406954585558761 : Int) * 1092485504595 * 1092485504595 := rfl
  have hBridge8 : (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) = N3.frac (49366406954585558761) (1193524577750191766114025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P06LogY ^ 2) = (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) := pow_two q11EdgeS001G015082P06LogY
  have hBridge10 : (q11EdgeS001G015082P06LogY ^ 2) = N3.frac (49366406954585558761) (1193524577750191766114025) := hBridge9.trans hBridge8
  have hInt11 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1424500917693773550203036929730129988249301700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49366406954585558761 : Int) * (49366406954585558761 : Int) * (1424500917693773550203036929730129988249301700625 : Int) = (2437042135605753422298354927050583855121 : Int) * 1193524577750191766114025 * 1193524577750191766114025 := rfl
  have hBridge15 : (q11EdgeS001G015082P06LogP1 * (q11EdgeS001G015082P06LogY ^ 2)) = N3.frac (2437042135605753422298354927050583855121) (1424500917693773550203036929730129988249301700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1424500917693773550203036929730129988249301700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1424500917693773550203036929730129988249301700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2437042135605753422298354927050583855121 : Int) * 1424500917693773550203036929730129988249301700625 = (2437042135605753422298354927050583855121 : Int) * 1424500917693773550203036929730129988249301700625 := rfl
  have hBridge19 : (q11EdgeS001G015082P06LogP1 * (q11EdgeS001G015082P06LogY ^ 2)) = q11EdgeS001G015082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P06LogY ^ 2) 1 q11EdgeS001G015082P06LogP1 q11EdgeS001G015082P06LogP2 q11EdgeS001G015082P06LogP1_exact hBridge19
theorem q11EdgeS001G015082P06LogP3_exact : (q11EdgeS001G015082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G015082P06LogP3 := by
  have hBridge1 : q11EdgeS001G015082P06LogP3 = N3.frac (120308013831785908122388906291942640018627448177965256265081) (1700176856295221751315609259642470580319628187990614723593798680163765625) := rfl
  have hBridge2 : q11EdgeS001G015082P06LogP2 = N3.frac (2437042135605753422298354927050583855121) (1424500917693773550203036929730129988249301700625) := rfl
  have hBridge3 : q11EdgeS001G015082P06LogY = N3.frac (-7026123181) (1092485504595) := rfl
  have hInt4 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7026123181 : Int) * (-7026123181 : Int) * (1193524577750191766114025 : Int) = (49366406954585558761 : Int) * 1092485504595 * 1092485504595 := rfl
  have hBridge8 : (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) = N3.frac (49366406954585558761) (1193524577750191766114025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P06LogY ^ 2) = (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) := pow_two q11EdgeS001G015082P06LogY
  have hBridge10 : (q11EdgeS001G015082P06LogY ^ 2) = N3.frac (49366406954585558761) (1193524577750191766114025) := hBridge9.trans hBridge8
  have hInt11 : (1424500917693773550203036929730129988249301700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1700176856295221751315609259642470580319628187990614723593798680163765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2437042135605753422298354927050583855121 : Int) * (49366406954585558761 : Int) * (1700176856295221751315609259642470580319628187990614723593798680163765625 : Int) = (120308013831785908122388906291942640018627448177965256265081 : Int) * 1424500917693773550203036929730129988249301700625 * 1193524577750191766114025 := rfl
  have hBridge15 : (q11EdgeS001G015082P06LogP2 * (q11EdgeS001G015082P06LogY ^ 2)) = N3.frac (120308013831785908122388906291942640018627448177965256265081) (1700176856295221751315609259642470580319628187990614723593798680163765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1700176856295221751315609259642470580319628187990614723593798680163765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1700176856295221751315609259642470580319628187990614723593798680163765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120308013831785908122388906291942640018627448177965256265081 : Int) * 1700176856295221751315609259642470580319628187990614723593798680163765625 = (120308013831785908122388906291942640018627448177965256265081 : Int) * 1700176856295221751315609259642470580319628187990614723593798680163765625 := rfl
  have hBridge19 : (q11EdgeS001G015082P06LogP2 * (q11EdgeS001G015082P06LogY ^ 2)) = q11EdgeS001G015082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P06LogY ^ 2) 2 q11EdgeS001G015082P06LogP2 q11EdgeS001G015082P06LogP3 q11EdgeS001G015082P06LogP2_exact hBridge19
theorem q11EdgeS001G015082P06LogP4_exact : (q11EdgeS001G015082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G015082P06LogP4 := by
  have hBridge1 : q11EdgeS001G015082P06LogP4 = N3.frac (5939174370717851452490016205440417382713143783840355161930567788732902317924641) (2029202864510403006390465024132195264661828636952534340680265344619680200683573022934517125390625) := rfl
  have hBridge2 : q11EdgeS001G015082P06LogP3 = N3.frac (120308013831785908122388906291942640018627448177965256265081) (1700176856295221751315609259642470580319628187990614723593798680163765625) := rfl
  have hBridge3 : q11EdgeS001G015082P06LogY = N3.frac (-7026123181) (1092485504595) := rfl
  have hInt4 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7026123181 : Int) * (-7026123181 : Int) * (1193524577750191766114025 : Int) = (49366406954585558761 : Int) * 1092485504595 * 1092485504595 := rfl
  have hBridge8 : (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) = N3.frac (49366406954585558761) (1193524577750191766114025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P06LogY ^ 2) = (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) := pow_two q11EdgeS001G015082P06LogY
  have hBridge10 : (q11EdgeS001G015082P06LogY ^ 2) = N3.frac (49366406954585558761) (1193524577750191766114025) := hBridge9.trans hBridge8
  have hInt11 : (1700176856295221751315609259642470580319628187990614723593798680163765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2029202864510403006390465024132195264661828636952534340680265344619680200683573022934517125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120308013831785908122388906291942640018627448177965256265081 : Int) * (49366406954585558761 : Int) * (2029202864510403006390465024132195264661828636952534340680265344619680200683573022934517125390625 : Int) = (5939174370717851452490016205440417382713143783840355161930567788732902317924641 : Int) * 1700176856295221751315609259642470580319628187990614723593798680163765625 * 1193524577750191766114025 := rfl
  have hBridge15 : (q11EdgeS001G015082P06LogP3 * (q11EdgeS001G015082P06LogY ^ 2)) = N3.frac (5939174370717851452490016205440417382713143783840355161930567788732902317924641) (2029202864510403006390465024132195264661828636952534340680265344619680200683573022934517125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2029202864510403006390465024132195264661828636952534340680265344619680200683573022934517125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2029202864510403006390465024132195264661828636952534340680265344619680200683573022934517125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5939174370717851452490016205440417382713143783840355161930567788732902317924641 : Int) * 2029202864510403006390465024132195264661828636952534340680265344619680200683573022934517125390625 = (5939174370717851452490016205440417382713143783840355161930567788732902317924641 : Int) * 2029202864510403006390465024132195264661828636952534340680265344619680200683573022934517125390625 := rfl
  have hBridge19 : (q11EdgeS001G015082P06LogP3 * (q11EdgeS001G015082P06LogY ^ 2)) = q11EdgeS001G015082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P06LogY ^ 2) 3 q11EdgeS001G015082P06LogP3 q11EdgeS001G015082P06LogP4 q11EdgeS001G015082P06LogP3_exact hBridge19
theorem q11EdgeS001G015082P06LogP5_exact : (q11EdgeS001G015082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G015082P06LogP5 := by
  have hBridge1 : q11EdgeS001G015082P06LogP5 = N3.frac (293195698959102051502022636396928617568760232939722753184239387941292369478594664351571494875329801) (2421903492034258341032405878122244090155549029395428301036247193224049665821040347072833938929249981484769723816416015625) := rfl
  have hBridge2 : q11EdgeS001G015082P06LogP4 = N3.frac (5939174370717851452490016205440417382713143783840355161930567788732902317924641) (2029202864510403006390465024132195264661828636952534340680265344619680200683573022934517125390625) := rfl
  have hBridge3 : q11EdgeS001G015082P06LogY = N3.frac (-7026123181) (1092485504595) := rfl
  have hInt4 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7026123181 : Int) * (-7026123181 : Int) * (1193524577750191766114025 : Int) = (49366406954585558761 : Int) * 1092485504595 * 1092485504595 := rfl
  have hBridge8 : (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) = N3.frac (49366406954585558761) (1193524577750191766114025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P06LogY ^ 2) = (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) := pow_two q11EdgeS001G015082P06LogY
  have hBridge10 : (q11EdgeS001G015082P06LogY ^ 2) = N3.frac (49366406954585558761) (1193524577750191766114025) := hBridge9.trans hBridge8
  have hInt11 : (2029202864510403006390465024132195264661828636952534340680265344619680200683573022934517125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2421903492034258341032405878122244090155549029395428301036247193224049665821040347072833938929249981484769723816416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5939174370717851452490016205440417382713143783840355161930567788732902317924641 : Int) * (49366406954585558761 : Int) * (2421903492034258341032405878122244090155549029395428301036247193224049665821040347072833938929249981484769723816416015625 : Int) = (293195698959102051502022636396928617568760232939722753184239387941292369478594664351571494875329801 : Int) * 2029202864510403006390465024132195264661828636952534340680265344619680200683573022934517125390625 * 1193524577750191766114025 := rfl
  have hBridge15 : (q11EdgeS001G015082P06LogP4 * (q11EdgeS001G015082P06LogY ^ 2)) = N3.frac (293195698959102051502022636396928617568760232939722753184239387941292369478594664351571494875329801) (2421903492034258341032405878122244090155549029395428301036247193224049665821040347072833938929249981484769723816416015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2421903492034258341032405878122244090155549029395428301036247193224049665821040347072833938929249981484769723816416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2421903492034258341032405878122244090155549029395428301036247193224049665821040347072833938929249981484769723816416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (293195698959102051502022636396928617568760232939722753184239387941292369478594664351571494875329801 : Int) * 2421903492034258341032405878122244090155549029395428301036247193224049665821040347072833938929249981484769723816416015625 = (293195698959102051502022636396928617568760232939722753184239387941292369478594664351571494875329801 : Int) * 2421903492034258341032405878122244090155549029395428301036247193224049665821040347072833938929249981484769723816416015625 := rfl
  have hBridge19 : (q11EdgeS001G015082P06LogP4 * (q11EdgeS001G015082P06LogY ^ 2)) = q11EdgeS001G015082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P06LogY ^ 2) 4 q11EdgeS001G015082P06LogP4 q11EdgeS001G015082P06LogP5 q11EdgeS001G015082P06LogP4_exact hBridge19
theorem q11EdgeS001G015082P06LogP6_exact : (q11EdgeS001G015082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G015082P06LogP6 := by
  have hBridge1 : q11EdgeS001G015082P06LogP6 = N3.frac (14474018192149189387078137209440832974550590762063195259932716407103791393105534493003355053120573524071952121739936561) (2890601342681903114036328712016702068267178657641682552169844340517746767548999676621405676224843265923917699112329181056823773935569179931640625) := rfl
  have hBridge2 : q11EdgeS001G015082P06LogP5 = N3.frac (293195698959102051502022636396928617568760232939722753184239387941292369478594664351571494875329801) (2421903492034258341032405878122244090155549029395428301036247193224049665821040347072833938929249981484769723816416015625) := rfl
  have hBridge3 : q11EdgeS001G015082P06LogY = N3.frac (-7026123181) (1092485504595) := rfl
  have hInt4 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7026123181 : Int) * (-7026123181 : Int) * (1193524577750191766114025 : Int) = (49366406954585558761 : Int) * 1092485504595 * 1092485504595 := rfl
  have hBridge8 : (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) = N3.frac (49366406954585558761) (1193524577750191766114025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P06LogY ^ 2) = (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) := pow_two q11EdgeS001G015082P06LogY
  have hBridge10 : (q11EdgeS001G015082P06LogY ^ 2) = N3.frac (49366406954585558761) (1193524577750191766114025) := hBridge9.trans hBridge8
  have hInt11 : (2421903492034258341032405878122244090155549029395428301036247193224049665821040347072833938929249981484769723816416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2890601342681903114036328712016702068267178657641682552169844340517746767548999676621405676224843265923917699112329181056823773935569179931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293195698959102051502022636396928617568760232939722753184239387941292369478594664351571494875329801 : Int) * (49366406954585558761 : Int) * (2890601342681903114036328712016702068267178657641682552169844340517746767548999676621405676224843265923917699112329181056823773935569179931640625 : Int) = (14474018192149189387078137209440832974550590762063195259932716407103791393105534493003355053120573524071952121739936561 : Int) * 2421903492034258341032405878122244090155549029395428301036247193224049665821040347072833938929249981484769723816416015625 * 1193524577750191766114025 := rfl
  have hBridge15 : (q11EdgeS001G015082P06LogP5 * (q11EdgeS001G015082P06LogY ^ 2)) = N3.frac (14474018192149189387078137209440832974550590762063195259932716407103791393105534493003355053120573524071952121739936561) (2890601342681903114036328712016702068267178657641682552169844340517746767548999676621405676224843265923917699112329181056823773935569179931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2890601342681903114036328712016702068267178657641682552169844340517746767548999676621405676224843265923917699112329181056823773935569179931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2890601342681903114036328712016702068267178657641682552169844340517746767548999676621405676224843265923917699112329181056823773935569179931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14474018192149189387078137209440832974550590762063195259932716407103791393105534493003355053120573524071952121739936561 : Int) * 2890601342681903114036328712016702068267178657641682552169844340517746767548999676621405676224843265923917699112329181056823773935569179931640625 = (14474018192149189387078137209440832974550590762063195259932716407103791393105534493003355053120573524071952121739936561 : Int) * 2890601342681903114036328712016702068267178657641682552169844340517746767548999676621405676224843265923917699112329181056823773935569179931640625 := rfl
  have hBridge19 : (q11EdgeS001G015082P06LogP5 * (q11EdgeS001G015082P06LogY ^ 2)) = q11EdgeS001G015082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P06LogY ^ 2) 5 q11EdgeS001G015082P06LogP5 q11EdgeS001G015082P06LogP6 q11EdgeS001G015082P06LogP5_exact hBridge19
def q11EdgeS001G015082P06LogPositive : QI := ⟨((373990284473 : Rat) / 549755813888), ((186995142237 : Rat) / 274877906944)⟩
theorem q11EdgeS001G015082P06LogPositive_exact : logPos q11EdgeS001G015082P06LogArgument q11EdgeS001G015082P06LogK = q11EdgeS001G015082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G015082P06LogArgument q11EdgeS001G015082P06LogK q11EdgeS001G015082P06LogDown q11EdgeS001G015082P06LogUp q11EdgeS001G015082P06LogY q11EdgeS001G015082P06LogH0 q11EdgeS001G015082P06LogP6 q11EdgeS001G015082P06LogPositive
    q11EdgeS001G015082P06LogDown_exact q11EdgeS001G015082P06LogUp_exact q11EdgeS001G015082P06LogY_exact q11EdgeS001G015082P06LogH0_exact q11EdgeS001G015082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P06LogDown = N3.frac (542729690707) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G015082P06LogUp = N3.frac (1085459381415) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G015082P06LogY = N3.frac (-7026123181) (1092485504595) := rfl
  have hBridge7 : q11EdgeS001G015082P06LogH0 = N3.frac (29900455362318077723909934601579553628412369399024757635782229860140378628086714053783656704623800553386391376250744236) (29900043111534053592992665162003013458710481844388003716496878928691971182975806753985604184311728166478638565634765625) := rfl
  have hBridge8 : q11EdgeS001G015082P06LogP6 = N3.frac (14474018192149189387078137209440832974550590762063195259932716407103791393105534493003355053120573524071952121739936561) (2890601342681903114036328712016702068267178657641682552169844340517746767548999676621405676224843265923917699112329181056823773935569179931640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (542729690707 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542729690706 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G015082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1092485504595 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1092485504594 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-7026123181 : Int) * 1 < (0 : Int) * 1092485504595 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7026123180 rfl
  have hBridge16 : q11EdgeS001G015082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G015082P06LogY) = N3.frac (7026123181) (1092485504595) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-7026123181) (1092485504595))
  have hInt18 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (29900043111534053592992665162003013458710481844388003716496878928691971182975806753985604184311728166478638565634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32665363686116534404066364555644739579349896955781814509181828102154671161158523315305171814663741728731889617666123950302685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-7026123181 : Int) * (29900455362318077723909934601579553628412369399024757635782229860140378628086714053783656704623800553386391376250744236 : Int) * (32665363686116534404066364555644739579349896955781814509181828102154671161158523315305171814663741728731889617666123950302685546875 : Int) = (-210084282543638799791323309460352100964220808861622888417676280288202702192917039291407831131303354952468752498613846945061734716 : Int) * 1092485504595 * 29900043111534053592992665162003013458710481844388003716496878928691971182975806753985604184311728166478638565634765625 := rfl
  have hBridge22 : (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogH0) = N3.frac (-210084282543638799791323309460352100964220808861622888417676280288202702192917039291407831131303354952468752498613846945061734716) (32665363686116534404066364555644739579349896955781814509181828102154671161158523315305171814663741728731889617666123950302685546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (32665363686116534404066364555644739579349896955781814509181828102154671161158523315305171814663741728731889617666123950302685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32665363686116534404066364555644739579349896955781814509181828102154671161158523315305171814663741728731889617666123950302685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-210084282543638799791323309460352100964220808861622888417676280288202702192917039291407831131303354952468752498613846945061734716 : Int) * (32665363686116534404066364555644739579349896955781814509181828102154671161158523315305171814663741728731889617666123950302685546875 : Int) = (-420168565087277599582646618920704201928441617723245776835352560576405404385834078582815662262606709904937504997227693890123469432 : Int) * 1 * 32665363686116534404066364555644739579349896955781814509181828102154671161158523315305171814663741728731889617666123950302685546875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogH0)) = N3.frac (-420168565087277599582646618920704201928441617723245776835352560576405404385834078582815662262606709904937504997227693890123469432) (32665363686116534404066364555644739579349896955781814509181828102154671161158523315305171814663741728731889617666123950302685546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2890601342681903114036328712016702068267178657641682552169844340517746767548999676621405676224843265923917699112329181056823773935569179931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3157940066442823434112880400108853199118648813070688315712079806493135580898199083101228204968695090047678996393984328952607236035992504556148755809326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7026123181 : Int) * (14474018192149189387078137209440832974550590762063195259932716407103791393105534493003355053120573524071952121739936561 : Int) * (3157940066442823434112880400108853199118648813070688315712079806493135580898199083101228204968695090047678996393984328952607236035992504556148755809326171875 : Int) = (101696234742075131762908881705550888610439088810576671602742579248250981780087079480685955249503948025496804314479102324711520541 : Int) * 1092485504595 * 2890601342681903114036328712016702068267178657641682552169844340517746767548999676621405676224843265923917699112329181056823773935569179931640625 := rfl
  have hBridge32 : ((-q11EdgeS001G015082P06LogY) * q11EdgeS001G015082P06LogP6) = N3.frac (101696234742075131762908881705550888610439088810576671602742579248250981780087079480685955249503948025496804314479102324711520541) (3157940066442823434112880400108853199118648813070688315712079806493135580898199083101228204968695090047678996393984328952607236035992504556148755809326171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1092485504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-7026123181 : Int) * (-7026123181 : Int) * (1193524577750191766114025 : Int) = (49366406954585558761 : Int) * 1092485504595 * 1092485504595 := rfl
  have hBridge37 : (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) = N3.frac (49366406954585558761) (1193524577750191766114025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G015082P06LogY ^ 2) = (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogY) := pow_two q11EdgeS001G015082P06LogY
  have hBridge39 : (q11EdgeS001G015082P06LogY ^ 2) = N3.frac (49366406954585558761) (1193524577750191766114025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1193524577750191766114025 - (49366406954585558761 : Int) * 1) * (1193524577750191766114025 : Int) = (1193475211343237180555264 : Int) * 1 * 1193524577750191766114025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G015082P06LogY ^ 2)) = N3.frac (1193475211343237180555264) (1193524577750191766114025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3157940066442823434112880400108853199118648813070688315712079806493135580898199083101228204968695090047678996393984328952607236035992504556148755809326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1193524577750191766114025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3157809448140222516155261498064768171494825937320279866962683489402627780383669421125116277003131094915223913452667954452139927255372015462462259200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1193475211343237180555264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (101696234742075131762908881705550888610439088810576671602742579248250981780087079480685955249503948025496804314479102324711520541 : Int) * 1193524577750191766114025 * (3157809448140222516155261498064768171494825937320279866962683489402627780383669421125116277003131094915223913452667954452139927255372015462462259200000000000 : Int) = (101696234742075131762908881705550888610439088810576671602742579248250981780087079480685955249503948025496804314479102324711520541 : Int) * 3157940066442823434112880400108853199118648813070688315712079806493135580898199083101228204968695090047678996393984328952607236035992504556148755809326171875 * (1193475211343237180555264 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G015082P06LogY) * q11EdgeS001G015082P06LogP6) / ((1 : Rat) - (q11EdgeS001G015082P06LogY ^ 2))) = N3.frac (101696234742075131762908881705550888610439088810576671602742579248250981780087079480685955249503948025496804314479102324711520541) (3157809448140222516155261498064768171494825937320279866962683489402627780383669421125116277003131094915223913452667954452139927255372015462462259200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3157809448140222516155261498064768171494825937320279866962683489402627780383669421125116277003131094915223913452667954452139927255372015462462259200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1578904724070111258077630749032384085747412968660139933481341744701313890191834710562558138501565547457611956726333977226069963627686007731231129600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (101696234742075131762908881705550888610439088810576671602742579248250981780087079480685955249503948025496804314479102324711520541 : Int) * (1578904724070111258077630749032384085747412968660139933481341744701313890191834710562558138501565547457611956726333977226069963627686007731231129600000000000 : Int) = (101696234742075131762908881705550888610439088810576671602742579248250981780087079480685955249503948025496804314479102324711520541 : Int) * 1 * 3157809448140222516155261498064768171494825937320279866962683489402627780383669421125116277003131094915223913452667954452139927255372015462462259200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G015082P06LogY) * q11EdgeS001G015082P06LogP6) / ((1 : Rat) - (q11EdgeS001G015082P06LogY ^ 2)))) = N3.frac (101696234742075131762908881705550888610439088810576671602742579248250981780087079480685955249503948025496804314479102324711520541) (1578904724070111258077630749032384085747412968660139933481341744701313890191834710562558138501565547457611956726333977226069963627686007731231129600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G015082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G015082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G015082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G015082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1085459381415 : Int) * 549755813888 - (542729690707 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G015082P06LogUp - q11EdgeS001G015082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1085459381414 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (542729690707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1085459381414 : Int) = (1 : Int) * 1099511627776 * (542729690707 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G015082P06LogUp - q11EdgeS001G015082P06LogDown) / q11EdgeS001G015082P06LogDown) = N3.frac (1) (1085459381414) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (32665363686116534404066364555644739579349896955781814509181828102154671161158523315305171814663741728731889617666123950302685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1578904724070111258077630749032384085747412968660139933481341744701313890191834710562558138501565547457611956726333977226069963627686007731231129600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (315780944814022251615526149806476817149482593732027986696268348940262778038366942112511627700313109491522391345266795445213992725537201546246225920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-420168565087277599582646618920704201928441617723245776835352560576405404385834078582815662262606709904937504997227693890123469432 : Int) * 1578904724070111258077630749032384085747412968660139933481341744701313890191834710562558138501565547457611956726333977226069963627686007731231129600000000000 - (101696234742075131762908881705550888610439088810576671602742579248250981780087079480685955249503948025496804314479102324711520541 : Int) * 32665363686116534404066364555644739579349896955781814509181828102154671161158523315305171814663741728731889617666123950302685546875) * (315780944814022251615526149806476817149482593732027986696268348940262778038366942112511627700313109491522391345266795445213992725537201546246225920000000000 : Int) = (-4061832212840319055749444344311886852605847785499459856525600098205659357081327039410018509429882055478256263580274291210444042892859455657897804056893497 : Int) * 32665363686116534404066364555644739579349896955781814509181828102154671161158523315305171814663741728731889617666123950302685546875 * 1578904724070111258077630749032384085747412968660139933481341744701313890191834710562558138501565547457611956726333977226069963627686007731231129600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082P06LogY) * q11EdgeS001G015082P06LogP6) / ((1 : Rat) - (q11EdgeS001G015082P06LogY ^ 2))))) = N3.frac (-4061832212840319055749444344311886852605847785499459856525600098205659357081327039410018509429882055478256263580274291210444042892859455657897804056893497) (315780944814022251615526149806476817149482593732027986696268348940262778038366942112511627700313109491522391345266795445213992725537201546246225920000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G015082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (315780944814022251615526149806476817149482593732027986696268348940262778038366942112511627700313109491522391345266795445213992725537201546246225920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (15418991445997180254664362783519375837377079772071679037903727975598768458904635845337481821304351049390741764905605246348339488551621169250304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4061832212840319055749444344311886852605847785499459856525600098205659357081327039410018509429882055478256263580274291210444042892859455657897804056893497 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 315780944814022251615526149806476817149482593732027986696268348940262778038366942112511627700313109491522391345266795445213992725537201546246225920000000000) * (15418991445997180254664362783519375837377079772071679037903727975598768458904635845337481821304351049390741764905605246348339488551621169250304000000000000000000000 : Int) = (10489298796853266013705236416576361463114062820720008676357736244459912790322158983841895930020824507092961691711900208959260652604500059067052185321833296418109643 : Int) * 315780944814022251615526149806476817149482593732027986696268348940262778038366942112511627700313109491522391345266795445213992725537201546246225920000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082P06LogY) * q11EdgeS001G015082P06LogP6) / ((1 : Rat) - (q11EdgeS001G015082P06LogY ^ 2))))) + ((q11EdgeS001G015082P06LogK : Rat) * L2.lo)) = N3.frac (10489298796853266013705236416576361463114062820720008676357736244459912790322158983841895930020824507092961691711900208959260652604500059067052185321833296418109643) (15418991445997180254664362783519375837377079772071679037903727975598768458904635845337481821304351049390741764905605246348339488551621169250304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (32665363686116534404066364555644739579349896955781814509181828102154671161158523315305171814663741728731889617666123950302685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1578904724070111258077630749032384085747412968660139933481341744701313890191834710562558138501565547457611956726333977226069963627686007731231129600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1578904724070111258077630749032384085747412968660139933481341744701313890191834710562558138501565547457611956726333977226069963627686007731231129600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-420168565087277599582646618920704201928441617723245776835352560576405404385834078582815662262606709904937504997227693890123469432 : Int) * 1578904724070111258077630749032384085747412968660139933481341744701313890191834710562558138501565547457611956726333977226069963627686007731231129600000000000 + (101696234742075131762908881705550888610439088810576671602742579248250981780087079480685955249503948025496804314479102324711520541 : Int) * 32665363686116534404066364555644739579349896955781814509181828102154671161158523315305171814663741728731889617666123950302685546875) * (1578904724070111258077630749032384085747412968660139933481341744701313890191834710562558138501565547457611956726333977226069963627686007731231129600000000000 : Int) = (-20309161064201595278747221518166964778878975401679535871526223270150119164253291991564934050647446717217122356529460957044324163470688649331284370861426403 : Int) * 32665363686116534404066364555644739579349896955781814509181828102154671161158523315305171814663741728731889617666123950302685546875 * 1578904724070111258077630749032384085747412968660139933481341744701313890191834710562558138501565547457611956726333977226069963627686007731231129600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P06LogY) * q11EdgeS001G015082P06LogP6) / ((1 : Rat) - (q11EdgeS001G015082P06LogY ^ 2))))) = N3.frac (-20309161064201595278747221518166964778878975401679535871526223270150119164253291991564934050647446717217122356529460957044324163470688649331284370861426403) (1578904724070111258077630749032384085747412968660139933481341744701313890191834710562558138501565547457611956726333977226069963627686007731231129600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1578904724070111258077630749032384085747412968660139933481341744701313890191834710562558138501565547457611956726333977226069963627686007731231129600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1085459381414 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1578904724070111258077630749032384085747412968660139933481341744701313890191834710562558138501565547457611956726333977226069963627686007731231129600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-20309161064201595278747221518166964778878975401679535871526223270150119164253291991564934050647446717217122356529460957044324163470688649331284370861426403 : Int) * 1085459381414 + (1 : Int) * 1578904724070111258077630749032384085747412968660139933481341744701313890191834710562558138501565547457611956726333977226069963627686007731231129600000000000) * (1578904724070111258077630749032384085747412968660139933481341744701313890191834710562558138501565547457611956726333977226069963627686007731231129600000000000 : Int) = (-20309161062746999417211331792043926737331618470644999813458987306539698208513632107861173864793747396193764755132544281681406577127748302232557970861426403 : Int) * 1578904724070111258077630749032384085747412968660139933481341744701313890191834710562558138501565547457611956726333977226069963627686007731231129600000000000 * 1085459381414 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P06LogY) * q11EdgeS001G015082P06LogP6) / ((1 : Rat) - (q11EdgeS001G015082P06LogY ^ 2))))) + ((q11EdgeS001G015082P06LogUp - q11EdgeS001G015082P06LogDown) / q11EdgeS001G015082P06LogDown)) = N3.frac (-20309161062746999417211331792043926737331618470644999813458987306539698208513632107861173864793747396193764755132544281681406577127748302232557970861426403) (1578904724070111258077630749032384085747412968660139933481341744701313890191834710562558138501565547457611956726333977226069963627686007731231129600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G015082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1578904724070111258077630749032384085747412968660139933481341744701313890191834710562558138501565547457611956726333977226069963627686007731231129600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (15418991445997180254664362783519375837377079772071679037903727975598768458904635845337481821304351049390741764905605246348339488551621169250304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-20309161062746999417211331792043926737331618470644999813458987306539698208513632107861173864793747396193764755132544281681406577127748302232557970861426403 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1578904724070111258077630749032384085747412968660139933481341744701313890191834710562558138501565547457611956726333977226069963627686007731231129600000000000) * (15418991445997180254664362783519375837377079772071679037903727975598768458904635845337481821304351049390741764905605246348339488551621169250304000000000000000000000 : Int) = (10489298796867471051430966833115283521549368008277476289198716968611755939837533445110355232487108663262493671216493887883366371296520400407706492089906803153766197 : Int) * 1578904724070111258077630749032384085747412968660139933481341744701313890191834710562558138501565547457611956726333977226069963627686007731231129600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P06LogY) * q11EdgeS001G015082P06LogP6) / ((1 : Rat) - (q11EdgeS001G015082P06LogY ^ 2))))) + ((q11EdgeS001G015082P06LogUp - q11EdgeS001G015082P06LogDown) / q11EdgeS001G015082P06LogDown)) + ((q11EdgeS001G015082P06LogK : Rat) * L2.hi)) = N3.frac (10489298796867471051430966833115283521549368008277476289198716968611755939837533445110355232487108663262493671216493887883366371296520400407706492089906803153766197) (15418991445997180254664362783519375837377079772071679037903727975598768458904635845337481821304351049390741764905605246348339488551621169250304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (15418991445997180254664362783519375837377079772071679037903727975598768458904635845337481821304351049390741764905605246348339488551621169250304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (747980568946 : Int) * 15418991445997180254664362783519375837377079772071679037903727975598768458904635845337481821304351049390741764905605246348339488551621169250304000000000000000000000 ≤ (10489298796853266013705236416576361463114062820720008676357736244459912790322158983841895930020824507092961691711900208959260652604500059067052185321833296418109643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6494740155415972357417450255786893712376312210205394673808137157710064214189762165025337622815995427903298634757759465441658221002550009687358177191643859772243968 rfl
  have hInt115 : (10489298796853266013705236416576361463114062820720008676357736244459912790322158983841895930020824507092961691711900208959260652604500059067052185321833296418109643 : Int) * 1099511627776 < ((747980568946 : Int)+1) * 15418991445997180254664362783519375837377079772071679037903727975598768458904635845337481821304351049390741764905605246348339488551621169250304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8924251290581207897246912527732482125000767561866284364095590817888704244714873680312144198488355621487443130147845780906681267549071159562945822808356140227756031 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082P06LogY) * q11EdgeS001G015082P06LogP6) / ((1 : Rat) - (q11EdgeS001G015082P06LogY ^ 2))))) + ((q11EdgeS001G015082P06LogK : Rat) * L2.lo))) = N3.frac (747980568946) 1099511627776 := root129_rdn_cert (747980568946 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (15418991445997180254664362783519375837377079772071679037903727975598768458904635845337481821304351049390741764905605246348339488551621169250304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((747980568948 : Int)-1) * 15418991445997180254664362783519375837377079772071679037903727975598768458904635845337481821304351049390741764905605246348339488551621169250304000000000000000000000 < (10489298796867471051430966833115283521549368008277476289198716968611755939837533445110355232487108663262493671216493887883366371296520400407706492089906803153766197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6694352861856131430017792002862516233647428977321391488336707496395215202747879702001479709632344179695822853175937343266953862016891799906409275733881688395087871 rfl
  have hInt119 : (10489298796867471051430966833115283521549368008277476289198716968611755939837533445110355232487108663262493671216493887883366371296520400407706492089906803153766197 : Int) * 1099511627776 ≤ (747980568948 : Int) * 15418991445997180254664362783519375837377079772071679037903727975598768458904635845337481821304351049390741764905605246348339488551621169250304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8724638584141048824646570780656859603729650794750287549567020479203553256156756143336002111672006869694918911729667903081385626534729369343894724266118311604912128 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P06LogY) * q11EdgeS001G015082P06LogP6) / ((1 : Rat) - (q11EdgeS001G015082P06LogY ^ 2))))) + ((q11EdgeS001G015082P06LogUp - q11EdgeS001G015082P06LogDown) / q11EdgeS001G015082P06LogDown)) + ((q11EdgeS001G015082P06LogK : Rat) * L2.hi))) = N3.frac (747980568948) 1099511627776 := root129_rup_cert (747980568948 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G015082P06LogPositive.lo = N3.frac (373990284473) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G015082P06LogPositive.hi = N3.frac (186995142237) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (747980568946 : Int) * 549755813888 = (373990284473 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082P06LogY) * q11EdgeS001G015082P06LogP6) / ((1 : Rat) - (q11EdgeS001G015082P06LogY ^ 2))))) + ((q11EdgeS001G015082P06LogK : Rat) * L2.lo))) = q11EdgeS001G015082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (747980568948 : Int) * 274877906944 = (186995142237 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G015082P06LogY * q11EdgeS001G015082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P06LogY) * q11EdgeS001G015082P06LogP6) / ((1 : Rat) - (q11EdgeS001G015082P06LogY ^ 2))))) + ((q11EdgeS001G015082P06LogUp - q11EdgeS001G015082P06LogDown) / q11EdgeS001G015082P06LogDown)) + ((q11EdgeS001G015082P06LogK : Rat) * L2.hi))) = q11EdgeS001G015082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G015082P06LogValue : QI := ⟨((373990284473 : Rat) / 549755813888), ((186995142237 : Rat) / 274877906944)⟩
theorem q11EdgeS001G015082P06LogValue_exact : logI q11EdgeS001G015082P06LogArgument = q11EdgeS001G015082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G015082P06LogArgument q11EdgeS001G015082P06LogK q11EdgeS001G015082P06LogPositive q11EdgeS001G015082P06LogValue q11EdgeS001G015082P06LogK_exact q11EdgeS001G015082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P06LogArgument = N3.frac (49540243931211193997206514438574969435734481) (25090793436335922336315924129178512025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25090793436335922336315924129178512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25090793436335922336315924129178512024999999 rfl
  have hInt7 : (0 : Int) * 25090793436335922336315924129178512025000000 < (49540243931211193997206514438574969435734481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49540243931211193997206514438574969435734480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G015082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082P06LogPositive.lo = N3.frac (373990284473) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G015082P06LogPositive.hi = N3.frac (186995142237) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G015082P06LogValue.lo = N3.frac (373990284473) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G015082P06LogValue.hi = N3.frac (186995142237) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (373990284473 : Int) * 549755813888 = (373990284473 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G015082P06LogPositive.lo = q11EdgeS001G015082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (186995142237 : Int) * 274877906944 = (186995142237 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G015082P06LogPositive.hi = q11EdgeS001G015082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G015082P06AtanMagnitude : Rat := ((2340522134462746990147 : Rat) / 162565943550000000000)
def q11EdgeS001G015082P06AtanReduced : Rat := ((162565943550000000000 : Rat) / 2340522134462746990147)
def q11EdgeS001G015082P06AtanRatio : Rat := ((162565943550000000000 : Rat) / 2340522134462746990147)
def q11EdgeS001G015082P06AtanDown : Rat := ((76368918961 : Rat) / 1099511627776)
def q11EdgeS001G015082P06AtanUp : Rat := ((38184459481 : Rat) / 549755813888)
def q11EdgeS001G015082P06AtanIndex : Nat := 0
theorem q11EdgeS001G015082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G015082P06AtanArgument = q11EdgeS001G015082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G015082P06AtanArgument = N3.frac (2340522134462746990147) (162565943550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (162565943550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162565943549999999999 rfl
  have hInt5 : (0 : Int) * 162565943550000000000 ≤ (2340522134462746990147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2340522134462746990147 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G015082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G015082P06AtanMagnitude = N3.frac (2340522134462746990147) (162565943550000000000) := rfl
  have hInt8 : (162565943550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (162565943550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2340522134462746990147 : Int) * 162565943550000000000 = (2340522134462746990147 : Int) * 162565943550000000000 := rfl
  have hBridge11 : q11EdgeS001G015082P06AtanArgument = q11EdgeS001G015082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G015082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G015082P06AtanMagnitude = q11EdgeS001G015082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G015082P06AtanMagnitude = N3.frac (2340522134462746990147) (162565943550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (162565943550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162565943549999999999 rfl
  have hInt5 : (1 : Int) * 162565943550000000000 < (2340522134462746990147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2177956190912746990146 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G015082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (162565943550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2340522134462746990147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2340522134462746990147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 162565943550000000000 * (2340522134462746990147 : Int) = (162565943550000000000 : Int) * 1 * (2340522134462746990147 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G015082P06AtanMagnitude) = N3.frac (162565943550000000000) (2340522134462746990147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G015082P06AtanReduced = N3.frac (162565943550000000000) (2340522134462746990147) := rfl
  have hInt14 : (2340522134462746990147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2340522134462746990147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (162565943550000000000 : Int) * 2340522134462746990147 = (162565943550000000000 : Int) * 2340522134462746990147 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G015082P06AtanMagnitude) = q11EdgeS001G015082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G015082P06AtanIndex_exact : atIdx q11EdgeS001G015082P06AtanReduced = q11EdgeS001G015082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G015082P06AtanReduced = N3.frac (162565943550000000000) (2340522134462746990147) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2340522134462746990147 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2340522134462746990146 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (162565943550000000000 : Int) * 8 < (1 : Int) * 2340522134462746990147 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1039994586062746990146 rfl
  have hBridge13 : q11EdgeS001G015082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G015082P06AtanIndex]
theorem q11EdgeS001G015082P06AtanRatio_exact : (q11EdgeS001G015082P06AtanReduced - (q11EdgeS001G015082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G015082P06AtanReduced * ((q11EdgeS001G015082P06AtanIndex : Rat) / 4)) = q11EdgeS001G015082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G015082P06AtanReduced = N3.frac (162565943550000000000) (2340522134462746990147) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G015082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G015082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G015082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G015082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2340522134462746990147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2340522134462746990147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((162565943550000000000 : Int) * 1 - (0 : Int) * 2340522134462746990147) * (2340522134462746990147 : Int) = (162565943550000000000 : Int) * 2340522134462746990147 * 1 := rfl
  have hBridge16 : (q11EdgeS001G015082P06AtanReduced - ((q11EdgeS001G015082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (162565943550000000000) (2340522134462746990147) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2340522134462746990147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (162565943550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2340522134462746990147 * 1 := rfl
  have hBridge22 : (q11EdgeS001G015082P06AtanReduced * ((q11EdgeS001G015082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G015082P06AtanReduced * ((q11EdgeS001G015082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2340522134462746990147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2340522134462746990147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (162565943550000000000 : Int) * 1 * (2340522134462746990147 : Int) = (162565943550000000000 : Int) * 2340522134462746990147 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082P06AtanReduced - ((q11EdgeS001G015082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082P06AtanReduced * ((q11EdgeS001G015082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (162565943550000000000) (2340522134462746990147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G015082P06AtanRatio = N3.frac (162565943550000000000) (2340522134462746990147) := rfl
  have hInt35 : (2340522134462746990147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2340522134462746990147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (162565943550000000000 : Int) * 2340522134462746990147 = (162565943550000000000 : Int) * 2340522134462746990147 := rfl
  have hBridge38 : ((q11EdgeS001G015082P06AtanReduced - ((q11EdgeS001G015082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082P06AtanReduced * ((q11EdgeS001G015082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G015082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G015082P06AtanDown_exact : rdn q11EdgeS001G015082P06AtanRatio = q11EdgeS001G015082P06AtanDown := by
  have hBridge1 : q11EdgeS001G015082P06AtanRatio = N3.frac (162565943550000000000) (2340522134462746990147) := rfl
  have hInt2 : 0 < (2340522134462746990147 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (76368918961 : Int) * 2340522134462746990147 ≤ (162565943550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 389557880817091522733 rfl
  have hInt4 : (162565943550000000000 : Int) * 1099511627776 < ((76368918961 : Int)+1) * 2340522134462746990147 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1950964253645655467413 rfl
  have hBridge5 : (rdn q11EdgeS001G015082P06AtanRatio) = N3.frac (76368918961) 1099511627776 := root129_rdn_cert (76368918961 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082P06AtanDown = N3.frac (76368918961) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76368918961 : Int) * 1099511627776 = (76368918961 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G015082P06AtanRatio) = q11EdgeS001G015082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G015082P06AtanUp_exact : rup q11EdgeS001G015082P06AtanRatio = q11EdgeS001G015082P06AtanUp := by
  have hBridge1 : q11EdgeS001G015082P06AtanRatio = N3.frac (162565943550000000000) (2340522134462746990147) := rfl
  have hInt2 : 0 < (2340522134462746990147 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((76368918962 : Int)-1) * 2340522134462746990147 < (162565943550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389557880817091522732 rfl
  have hInt4 : (162565943550000000000 : Int) * 1099511627776 ≤ (76368918962 : Int) * 2340522134462746990147 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1950964253645655467414 rfl
  have hBridge5 : (rup q11EdgeS001G015082P06AtanRatio) = N3.frac (76368918962) 1099511627776 := root129_rup_cert (76368918962 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082P06AtanUp = N3.frac (38184459481) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76368918962 : Int) * 549755813888 = (38184459481 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G015082P06AtanRatio) = q11EdgeS001G015082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G015082P06AtanH0 : Rat := ((8933148887315192302769789732625821304726562861900249494576383312774421498942591018459285595097870133718748545190821289665573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G015082P06AtanH1 : Rat := ((2459948436217029349297168476025945811376656234566429370395712172921521950609504449991529854938231227 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G015082P06AtanH2 : Rat := ((1220221510479767427877962188105146989169096000831659958641136356956214766693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G015082P06AtanH3 : Rat := ((144147900242909478297111350948595797310947524178815 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G015082P06AtanH4 : Rat := ((13245694109711474853892247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G015082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082P06AtanP1 : Rat := ((5832211783271785319521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G015082P06AtanP2 : Rat := ((34014694284934258174987459491793132063669441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G015082P06AtanP3 : Rat := ((198380900812981034463165927099839169628353060692381052137908457761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G015082P06AtanP4 : Rat := ((1156999427297539285065925258631885686713486433039372166025924138074649608212221717252481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G015082P06AtanP5 : Rat := ((6747865693123415924300560949318898561526213734465038264202131376859680031247578229486490219184383866814981601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G015082P06AtanP6 : Rat := ((39354981807369819260405909331600353521165106138391618643264456784474706908240961743099832608999845445607307467536231866017521133121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G015082P06AtanH6_exact : hsum (-q11EdgeS001G015082P06AtanDown ^ 2) 6 0 = q11EdgeS001G015082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G015082P06AtanDown = N3.frac (76368918961) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76368918961 : Int) * (76368918961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5832211783271785319521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P06AtanDown ^ 2) = (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) := pow_two q11EdgeS001G015082P06AtanDown
  have hBridge8 : (q11EdgeS001G015082P06AtanDown ^ 2) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P06AtanDown ^ 2)) = N3.frac (-5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G015082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G015082P06AtanH5_exact : hsum (-q11EdgeS001G015082P06AtanDown ^ 2) 5 1 = q11EdgeS001G015082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G015082P06AtanDown = N3.frac (76368918961) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76368918961 : Int) * (76368918961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5832211783271785319521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P06AtanDown ^ 2) = (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) := pow_two q11EdgeS001G015082P06AtanDown
  have hBridge8 : (q11EdgeS001G015082P06AtanDown ^ 2) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P06AtanDown ^ 2)) = N3.frac (-5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5832211783271785319521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P06AtanDown ^ 2)) * q11EdgeS001G015082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082P06AtanDown ^ 2)) * q11EdgeS001G015082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082P06AtanDown ^ 2)) * q11EdgeS001G015082P06AtanH6)) = q11EdgeS001G015082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P06AtanDown ^ 2) 5 0 q11EdgeS001G015082P06AtanH6 q11EdgeS001G015082P06AtanH5 q11EdgeS001G015082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_629ad2f28a550bed : q11EdgeS001G015082P06AtanH4 = N3.frac (13245694109711474853892247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G015082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P06AtanH4_exact : hsum (-q11EdgeS001G015082P06AtanDown ^ 2) 4 2 = q11EdgeS001G015082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G015082P06AtanDown = N3.frac (76368918961) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76368918961 : Int) * (76368918961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5832211783271785319521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P06AtanDown ^ 2) = (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) := pow_two q11EdgeS001G015082P06AtanDown
  have hBridge8 : (q11EdgeS001G015082P06AtanDown ^ 2) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P06AtanDown ^ 2)) = N3.frac (-5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P06AtanH4 = N3.frac (13245694109711474853892247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_629ad2f28a550bed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5832211783271785319521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5832211783271785319521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P06AtanDown ^ 2)) * q11EdgeS001G015082P06AtanH5) = N3.frac (-5832211783271785319521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5832211783271785319521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13245694109711474853892247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082P06AtanDown ^ 2)) * q11EdgeS001G015082P06AtanH5)) = N3.frac (13245694109711474853892247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13245694109711474853892247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13245694109711474853892247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082P06AtanDown ^ 2)) * q11EdgeS001G015082P06AtanH5)) = q11EdgeS001G015082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P06AtanDown ^ 2) 4 1 q11EdgeS001G015082P06AtanH5 q11EdgeS001G015082P06AtanH4 q11EdgeS001G015082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_78ce7bcbc4d50977 : q11EdgeS001G015082P06AtanH3 = N3.frac (144147900242909478297111350948595797310947524178815) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G015082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P06AtanH3_exact : hsum (-q11EdgeS001G015082P06AtanDown ^ 2) 3 3 = q11EdgeS001G015082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G015082P06AtanDown = N3.frac (76368918961) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76368918961 : Int) * (76368918961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5832211783271785319521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P06AtanDown ^ 2) = (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) := pow_two q11EdgeS001G015082P06AtanDown
  have hBridge8 : (q11EdgeS001G015082P06AtanDown ^ 2) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P06AtanDown ^ 2)) = N3.frac (-5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P06AtanH3 = N3.frac (144147900242909478297111350948595797310947524178815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_78ce7bcbc4d50977
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P06AtanH4 = N3.frac (13245694109711474853892247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_629ad2f28a550bed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5832211783271785319521 : Int) * (13245694109711474853892247 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-77251693264272943579063927188031662141399653687 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P06AtanDown ^ 2)) * q11EdgeS001G015082P06AtanH4) = N3.frac (-77251693264272943579063927188031662141399653687) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-77251693264272943579063927188031662141399653687 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144147900242909478297111350948595797310947524178815 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082P06AtanDown ^ 2)) * q11EdgeS001G015082P06AtanH4)) = N3.frac (144147900242909478297111350948595797310947524178815) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144147900242909478297111350948595797310947524178815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144147900242909478297111350948595797310947524178815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082P06AtanDown ^ 2)) * q11EdgeS001G015082P06AtanH4)) = q11EdgeS001G015082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P06AtanDown ^ 2) 3 2 q11EdgeS001G015082P06AtanH4 q11EdgeS001G015082P06AtanH3 q11EdgeS001G015082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c57b2dee66deb2b5 : q11EdgeS001G015082P06AtanH2 = N3.frac (1220221510479767427877962188105146989169096000831659958641136356956214766693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G015082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P06AtanH2_exact : hsum (-q11EdgeS001G015082P06AtanDown ^ 2) 2 4 = q11EdgeS001G015082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G015082P06AtanDown = N3.frac (76368918961) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76368918961 : Int) * (76368918961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5832211783271785319521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P06AtanDown ^ 2) = (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) := pow_two q11EdgeS001G015082P06AtanDown
  have hBridge8 : (q11EdgeS001G015082P06AtanDown ^ 2) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P06AtanDown ^ 2)) = N3.frac (-5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P06AtanH2 = N3.frac (1220221510479767427877962188105146989169096000831659958641136356956214766693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c57b2dee66deb2b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P06AtanH3 = N3.frac (144147900242909478297111350948595797310947524178815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_78ce7bcbc4d50977
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5832211783271785319521 : Int) * (144147900242909478297111350948595797310947524178815 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-840701082330582504652595981939108459870067940628795867427348107914147615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P06AtanDown ^ 2)) * q11EdgeS001G015082P06AtanH3) = N3.frac (-840701082330582504652595981939108459870067940628795867427348107914147615) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-840701082330582504652595981939108459870067940628795867427348107914147615 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220221510479767427877962188105146989169096000831659958641136356956214766693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082P06AtanDown ^ 2)) * q11EdgeS001G015082P06AtanH3)) = N3.frac (1220221510479767427877962188105146989169096000831659958641136356956214766693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220221510479767427877962188105146989169096000831659958641136356956214766693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220221510479767427877962188105146989169096000831659958641136356956214766693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082P06AtanDown ^ 2)) * q11EdgeS001G015082P06AtanH3)) = q11EdgeS001G015082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P06AtanDown ^ 2) 2 3 q11EdgeS001G015082P06AtanH3 q11EdgeS001G015082P06AtanH2 q11EdgeS001G015082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e23d8fcdf64bf82f : q11EdgeS001G015082P06AtanH1 = N3.frac (2459948436217029349297168476025945811376656234566429370395712172921521950609504449991529854938231227) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G015082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P06AtanH1_exact : hsum (-q11EdgeS001G015082P06AtanDown ^ 2) 1 5 = q11EdgeS001G015082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G015082P06AtanDown = N3.frac (76368918961) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76368918961 : Int) * (76368918961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5832211783271785319521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P06AtanDown ^ 2) = (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) := pow_two q11EdgeS001G015082P06AtanDown
  have hBridge8 : (q11EdgeS001G015082P06AtanDown ^ 2) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P06AtanDown ^ 2)) = N3.frac (-5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P06AtanH1 = N3.frac (2459948436217029349297168476025945811376656234566429370395712172921521950609504449991529854938231227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e23d8fcdf64bf82f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P06AtanH2 = N3.frac (1220221510479767427877962188105146989169096000831659958641136356956214766693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c57b2dee66deb2b5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5832211783271785319521 : Int) * (1220221510479767427877962188105146989169096000831659958641136356956214766693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7116590271621795869081594599886880989467488755504578893120884113141832667135385284991355473514053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P06AtanDown ^ 2)) * q11EdgeS001G015082P06AtanH2) = N3.frac (-7116590271621795869081594599886880989467488755504578893120884113141832667135385284991355473514053) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7116590271621795869081594599886880989467488755504578893120884113141832667135385284991355473514053 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459948436217029349297168476025945811376656234566429370395712172921521950609504449991529854938231227 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082P06AtanDown ^ 2)) * q11EdgeS001G015082P06AtanH2)) = N3.frac (2459948436217029349297168476025945811376656234566429370395712172921521950609504449991529854938231227) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459948436217029349297168476025945811376656234566429370395712172921521950609504449991529854938231227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459948436217029349297168476025945811376656234566429370395712172921521950609504449991529854938231227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082P06AtanDown ^ 2)) * q11EdgeS001G015082P06AtanH2)) = q11EdgeS001G015082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P06AtanDown ^ 2) 1 4 q11EdgeS001G015082P06AtanH2 q11EdgeS001G015082P06AtanH1 q11EdgeS001G015082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7807a6d40655a432 : q11EdgeS001G015082P06AtanH0 = N3.frac (8933148887315192302769789732625821304726562861900249494576383312774421498942591018459285595097870133718748545190821289665573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G015082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P06AtanH0_exact : hsum (-q11EdgeS001G015082P06AtanDown ^ 2) 0 6 = q11EdgeS001G015082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G015082P06AtanDown = N3.frac (76368918961) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76368918961 : Int) * (76368918961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5832211783271785319521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P06AtanDown ^ 2) = (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) := pow_two q11EdgeS001G015082P06AtanDown
  have hBridge8 : (q11EdgeS001G015082P06AtanDown ^ 2) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P06AtanDown ^ 2)) = N3.frac (-5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P06AtanH0 = N3.frac (8933148887315192302769789732625821304726562861900249494576383312774421498942591018459285595097870133718748545190821289665573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7807a6d40655a432
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P06AtanH1 = N3.frac (2459948436217029349297168476025945811376656234566429370395712172921521950609504449991529854938231227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e23d8fcdf64bf82f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5832211783271785319521 : Int) * (2459948436217029349297168476025945811376656234566429370395712172921521950609504449991529854938231227 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-14346940255945960387970198364614839825867710253009977381851357638922511345763720932435554017807452206655945694748774882267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P06AtanDown ^ 2)) * q11EdgeS001G015082P06AtanH1) = N3.frac (-14346940255945960387970198364614839825867710253009977381851357638922511345763720932435554017807452206655945694748774882267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-14346940255945960387970198364614839825867710253009977381851357638922511345763720932435554017807452206655945694748774882267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8933148887315192302769789732625821304726562861900249494576383312774421498942591018459285595097870133718748545190821289665573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082P06AtanDown ^ 2)) * q11EdgeS001G015082P06AtanH1)) = N3.frac (8933148887315192302769789732625821304726562861900249494576383312774421498942591018459285595097870133718748545190821289665573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8933148887315192302769789732625821304726562861900249494576383312774421498942591018459285595097870133718748545190821289665573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8933148887315192302769789732625821304726562861900249494576383312774421498942591018459285595097870133718748545190821289665573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082P06AtanDown ^ 2)) * q11EdgeS001G015082P06AtanH1)) = q11EdgeS001G015082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P06AtanDown ^ 2) 0 5 q11EdgeS001G015082P06AtanH1 q11EdgeS001G015082P06AtanH0 q11EdgeS001G015082P06AtanH1_exact hBridge33
theorem q11EdgeS001G015082P06AtanP0_exact : (q11EdgeS001G015082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G015082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G015082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7ea67ca6126a0838 : q11EdgeS001G015082P06AtanP1 = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G015082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P06AtanP1_exact : (q11EdgeS001G015082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G015082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G015082P06AtanP1 = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7ea67ca6126a0838
  have hBridge2 : q11EdgeS001G015082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082P06AtanDown = N3.frac (76368918961) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76368918961 : Int) * (76368918961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5832211783271785319521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P06AtanDown ^ 2) = (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) := pow_two q11EdgeS001G015082P06AtanDown
  have hBridge10 : (q11EdgeS001G015082P06AtanDown ^ 2) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5832211783271785319521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5832211783271785319521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P06AtanP0 * (q11EdgeS001G015082P06AtanDown ^ 2)) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5832211783271785319521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5832211783271785319521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P06AtanP0 * (q11EdgeS001G015082P06AtanDown ^ 2)) = q11EdgeS001G015082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P06AtanDown ^ 2) 0 q11EdgeS001G015082P06AtanP0 q11EdgeS001G015082P06AtanP1 q11EdgeS001G015082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c56f1680edeb19c4 : q11EdgeS001G015082P06AtanP2 = N3.frac (34014694284934258174987459491793132063669441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G015082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P06AtanP2_exact : (q11EdgeS001G015082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G015082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G015082P06AtanP2 = N3.frac (34014694284934258174987459491793132063669441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c56f1680edeb19c4
  have hBridge2 : q11EdgeS001G015082P06AtanP1 = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7ea67ca6126a0838
  have hBridge3 : q11EdgeS001G015082P06AtanDown = N3.frac (76368918961) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76368918961 : Int) * (76368918961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5832211783271785319521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P06AtanDown ^ 2) = (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) := pow_two q11EdgeS001G015082P06AtanDown
  have hBridge10 : (q11EdgeS001G015082P06AtanDown ^ 2) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5832211783271785319521 : Int) * (5832211783271785319521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (34014694284934258174987459491793132063669441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P06AtanP1 * (q11EdgeS001G015082P06AtanDown ^ 2)) = N3.frac (34014694284934258174987459491793132063669441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34014694284934258174987459491793132063669441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (34014694284934258174987459491793132063669441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P06AtanP1 * (q11EdgeS001G015082P06AtanDown ^ 2)) = q11EdgeS001G015082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P06AtanDown ^ 2) 1 q11EdgeS001G015082P06AtanP1 q11EdgeS001G015082P06AtanP2 q11EdgeS001G015082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_99cf50fe599a0812 : q11EdgeS001G015082P06AtanP3 = N3.frac (198380900812981034463165927099839169628353060692381052137908457761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G015082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P06AtanP3_exact : (q11EdgeS001G015082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G015082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G015082P06AtanP3 = N3.frac (198380900812981034463165927099839169628353060692381052137908457761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99cf50fe599a0812
  have hBridge2 : q11EdgeS001G015082P06AtanP2 = N3.frac (34014694284934258174987459491793132063669441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c56f1680edeb19c4
  have hBridge3 : q11EdgeS001G015082P06AtanDown = N3.frac (76368918961) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76368918961 : Int) * (76368918961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5832211783271785319521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P06AtanDown ^ 2) = (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) := pow_two q11EdgeS001G015082P06AtanDown
  have hBridge10 : (q11EdgeS001G015082P06AtanDown ^ 2) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34014694284934258174987459491793132063669441 : Int) * (5832211783271785319521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (198380900812981034463165927099839169628353060692381052137908457761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P06AtanP2 * (q11EdgeS001G015082P06AtanDown ^ 2)) = N3.frac (198380900812981034463165927099839169628353060692381052137908457761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (198380900812981034463165927099839169628353060692381052137908457761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (198380900812981034463165927099839169628353060692381052137908457761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P06AtanP2 * (q11EdgeS001G015082P06AtanDown ^ 2)) = q11EdgeS001G015082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P06AtanDown ^ 2) 2 q11EdgeS001G015082P06AtanP2 q11EdgeS001G015082P06AtanP3 q11EdgeS001G015082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f2c143e7ae701c3c : q11EdgeS001G015082P06AtanP4 = N3.frac (1156999427297539285065925258631885686713486433039372166025924138074649608212221717252481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G015082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P06AtanP4_exact : (q11EdgeS001G015082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G015082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G015082P06AtanP4 = N3.frac (1156999427297539285065925258631885686713486433039372166025924138074649608212221717252481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f2c143e7ae701c3c
  have hBridge2 : q11EdgeS001G015082P06AtanP3 = N3.frac (198380900812981034463165927099839169628353060692381052137908457761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99cf50fe599a0812
  have hBridge3 : q11EdgeS001G015082P06AtanDown = N3.frac (76368918961) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76368918961 : Int) * (76368918961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5832211783271785319521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P06AtanDown ^ 2) = (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) := pow_two q11EdgeS001G015082P06AtanDown
  have hBridge10 : (q11EdgeS001G015082P06AtanDown ^ 2) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (198380900812981034463165927099839169628353060692381052137908457761 : Int) * (5832211783271785319521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1156999427297539285065925258631885686713486433039372166025924138074649608212221717252481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P06AtanP3 * (q11EdgeS001G015082P06AtanDown ^ 2)) = N3.frac (1156999427297539285065925258631885686713486433039372166025924138074649608212221717252481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1156999427297539285065925258631885686713486433039372166025924138074649608212221717252481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1156999427297539285065925258631885686713486433039372166025924138074649608212221717252481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P06AtanP3 * (q11EdgeS001G015082P06AtanDown ^ 2)) = q11EdgeS001G015082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P06AtanDown ^ 2) 3 q11EdgeS001G015082P06AtanP3 q11EdgeS001G015082P06AtanP4 q11EdgeS001G015082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4a54084f93f20615 : q11EdgeS001G015082P06AtanP5 = N3.frac (6747865693123415924300560949318898561526213734465038264202131376859680031247578229486490219184383866814981601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G015082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P06AtanP5_exact : (q11EdgeS001G015082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G015082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G015082P06AtanP5 = N3.frac (6747865693123415924300560949318898561526213734465038264202131376859680031247578229486490219184383866814981601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a54084f93f20615
  have hBridge2 : q11EdgeS001G015082P06AtanP4 = N3.frac (1156999427297539285065925258631885686713486433039372166025924138074649608212221717252481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f2c143e7ae701c3c
  have hBridge3 : q11EdgeS001G015082P06AtanDown = N3.frac (76368918961) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76368918961 : Int) * (76368918961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5832211783271785319521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P06AtanDown ^ 2) = (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) := pow_two q11EdgeS001G015082P06AtanDown
  have hBridge10 : (q11EdgeS001G015082P06AtanDown ^ 2) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1156999427297539285065925258631885686713486433039372166025924138074649608212221717252481 : Int) * (5832211783271785319521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6747865693123415924300560949318898561526213734465038264202131376859680031247578229486490219184383866814981601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P06AtanP4 * (q11EdgeS001G015082P06AtanDown ^ 2)) = N3.frac (6747865693123415924300560949318898561526213734465038264202131376859680031247578229486490219184383866814981601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6747865693123415924300560949318898561526213734465038264202131376859680031247578229486490219184383866814981601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6747865693123415924300560949318898561526213734465038264202131376859680031247578229486490219184383866814981601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P06AtanP4 * (q11EdgeS001G015082P06AtanDown ^ 2)) = q11EdgeS001G015082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P06AtanDown ^ 2) 4 q11EdgeS001G015082P06AtanP4 q11EdgeS001G015082P06AtanP5 q11EdgeS001G015082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5f9040b0f2ea4704 : q11EdgeS001G015082P06AtanP6 = N3.frac (39354981807369819260405909331600353521165106138391618643264456784474706908240961743099832608999845445607307467536231866017521133121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G015082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P06AtanP6_exact : (q11EdgeS001G015082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G015082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G015082P06AtanP6 = N3.frac (39354981807369819260405909331600353521165106138391618643264456784474706908240961743099832608999845445607307467536231866017521133121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5f9040b0f2ea4704
  have hBridge2 : q11EdgeS001G015082P06AtanP5 = N3.frac (6747865693123415924300560949318898561526213734465038264202131376859680031247578229486490219184383866814981601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a54084f93f20615
  have hBridge3 : q11EdgeS001G015082P06AtanDown = N3.frac (76368918961) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76368918961 : Int) * (76368918961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5832211783271785319521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P06AtanDown ^ 2) = (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanDown) := pow_two q11EdgeS001G015082P06AtanDown
  have hBridge10 : (q11EdgeS001G015082P06AtanDown ^ 2) = N3.frac (5832211783271785319521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6747865693123415924300560949318898561526213734465038264202131376859680031247578229486490219184383866814981601 : Int) * (5832211783271785319521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (39354981807369819260405909331600353521165106138391618643264456784474706908240961743099832608999845445607307467536231866017521133121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P06AtanP5 * (q11EdgeS001G015082P06AtanDown ^ 2)) = N3.frac (39354981807369819260405909331600353521165106138391618643264456784474706908240961743099832608999845445607307467536231866017521133121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39354981807369819260405909331600353521165106138391618643264456784474706908240961743099832608999845445607307467536231866017521133121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (39354981807369819260405909331600353521165106138391618643264456784474706908240961743099832608999845445607307467536231866017521133121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P06AtanP5 * (q11EdgeS001G015082P06AtanDown ^ 2)) = q11EdgeS001G015082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P06AtanDown ^ 2) 5 q11EdgeS001G015082P06AtanP5 q11EdgeS001G015082P06AtanP6 q11EdgeS001G015082P06AtanP5_exact hBridge19
def q11EdgeS001G015082P06AtanSeries : QI := ⟨((10721714061179619296562201594889414446359851520287661845743774790985970157744854459254646840639730884502322266842330816217802845299232734889140284180122090651399 : Rat) / (45045 * 2 ^ 520)), ((10721714061320259288108280830431423303805895470302553711966412074163123973116055179312039552686482079997270186847790173298290711182042059834930689449960042086649 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G015082P06AtanShifted : QI := ⟨((10721714061179619296562201594889414446359851520287661845743774790985970157744854459254646840639730884502322266842330816217802845299232734889140284180122090651399 : Rat) / (45045 * 2 ^ 520)), ((10721714061320259288108280830431423303805895470302553711966412074163123973116055179312039552686482079997270186847790173298290711182042059834930689449960042086649 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G015082P06AtanPositive : QI := ⟨((4427774129129441852575780385759247917555360297254796686395091635428763162184671822005179907788602613730004619753407628821272170774784056795140490696192195789629734648333499307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4427774129132124347546467131632574546125429481629633517676799238233224484888732085378648777833065194175572698129022699319793377568557373427821303629989193660772951597051249749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G015082P06AtanValue : QI := ⟨((825431180813 : Rat) / 549755813888), ((412715590407 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_a5bd22e0776c70db : q11EdgeS001G015082P06AtanSeries.lo = N3.frac (10721714061179619296562201594889414446359851520287661845743774790985970157744854459254646840639730884502322266842330816217802845299232734889140284180122090651399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e90f6001698c485d : q11EdgeS001G015082P06AtanSeries.hi = N3.frac (10721714061320259288108280830431423303805895470302553711966412074163123973116055179312039552686482079997270186847790173298290711182042059834930689449960042086649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P06AtanSeries_exact : atser q11EdgeS001G015082P06AtanRatio = q11EdgeS001G015082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G015082P06AtanRatio q11EdgeS001G015082P06AtanDown q11EdgeS001G015082P06AtanUp q11EdgeS001G015082P06AtanH0 q11EdgeS001G015082P06AtanP6 q11EdgeS001G015082P06AtanSeries
    q11EdgeS001G015082P06AtanDown_exact q11EdgeS001G015082P06AtanUp_exact q11EdgeS001G015082P06AtanH0_exact q11EdgeS001G015082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P06AtanDown = N3.frac (76368918961) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G015082P06AtanUp = N3.frac (38184459481) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G015082P06AtanH0 = N3.frac (8933148887315192302769789732625821304726562861900249494576383312774421498942591018459285595097870133718748545190821289665573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7807a6d40655a432
  have hBridge7 : q11EdgeS001G015082P06AtanP6 = N3.frac (39354981807369819260405909331600353521165106138391618643264456784474706908240961743099832608999845445607307467536231866017521133121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5f9040b0f2ea4704
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (76368918961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76368918961 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G015082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (76368918961 : Int) * (8933148887315192302769789732625821304726562861900249494576383312774421498942591018459285595097870133718748545190821289665573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (682214923441921241834357047929911204956730165464532388116985026237742511526402880680083636689983903105669341214014477351503651228629653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanH0) = N3.frac (682214923441921241834357047929911204956730165464532388116985026237742511526402880680083636689983903105669341214014477351503651228629653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (76368918961 : Int) * (39354981807369819260405909331600353521165106138391618643264456784474706908240961743099832608999845445607307467536231866017521133121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3005497416358655039655155845710501074496808988983793175049080068665235534829680870419492417449374396097109397417684629707197881221422542007281 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanP6) = N3.frac (3005497416358655039655155845710501074496808988983793175049080068665235534829680870419492417449374396097109397417684629707197881221422542007281) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3005497416358655039655155845710501074496808988983793175049080068665235534829680870419492417449374396097109397417684629707197881221422542007281 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3005497416358655039655155845710501074496808988983793175049080068665235534829680870419492417449374396097109397417684629707197881221422542007281 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanP6) / (13 : Rat)) = N3.frac (3005497416358655039655155845710501074496808988983793175049080068665235534829680870419492417449374396097109397417684629707197881221422542007281) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((682214923441921241834357047929911204956730165464532388116985026237742511526402880680083636689983903105669341214014477351503651228629653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3005497416358655039655155845710501074496808988983793175049080068665235534829680870419492417449374396097109397417684629707197881221422542007281 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10721714061179619296562201594889414446359851520287661845743774790985970157744854459254646840639730884502322266842330816217802845299232734889140284180122090651399 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanH0) - ((q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanP6) / (13 : Rat))) = N3.frac (10721714061179619296562201594889414446359851520287661845743774790985970157744854459254646840639730884502322266842330816217802845299232734889140284180122090651399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((682214923441921241834357047929911204956730165464532388116985026237742511526402880680083636689983903105669341214014477351503651228629653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3005497416358655039655155845710501074496808988983793175049080068665235534829680870419492417449374396097109397417684629707197881221422542007281 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10721714061179640124659296960368839256589862294060108108630068448672673247869730309336903210328162891584775191006895769185926949853716605770457148638338201108729 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanH0) + ((q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanP6) / (13 : Rat))) = N3.frac (10721714061179640124659296960368839256589862294060108108630068448672673247869730309336903210328162891584775191006895769185926949853716605770457148638338201108729) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((38184459481 : Int) * 1099511627776 - (76368918961 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G015082P06AtanUp - q11EdgeS001G015082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10721714061179640124659296960368839256589862294060108108630068448672673247869730309336903210328162891584775191006895769185926949853716605770457148638338201108729 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10721714061320259288108280830431423303805895470302553711966412074163123973116055179312039552686482079997270186847790173298290711182042059834930689449960042086649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanH0) + ((q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G015082P06AtanUp - q11EdgeS001G015082P06AtanDown)) = N3.frac (10721714061320259288108280830431423303805895470302553711966412074163123973116055179312039552686482079997270186847790173298290711182042059834930689449960042086649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G015082P06AtanSeries.lo = N3.frac (10721714061179619296562201594889414446359851520287661845743774790985970157744854459254646840639730884502322266842330816217802845299232734889140284180122090651399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5bd22e0776c70db
  have hBridge52 : q11EdgeS001G015082P06AtanSeries.hi = N3.frac (10721714061320259288108280830431423303805895470302553711966412074163123973116055179312039552686482079997270186847790173298290711182042059834930689449960042086649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e90f6001698c485d
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10721714061179619296562201594889414446359851520287661845743774790985970157744854459254646840639730884502322266842330816217802845299232734889140284180122090651399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10721714061179619296562201594889414446359851520287661845743774790985970157744854459254646840639730884502322266842330816217802845299232734889140284180122090651399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanH0) - ((q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanP6) / (13 : Rat))) = q11EdgeS001G015082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10721714061320259288108280830431423303805895470302553711966412074163123973116055179312039552686482079997270186847790173298290711182042059834930689449960042086649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10721714061320259288108280830431423303805895470302553711966412074163123973116055179312039552686482079997270186847790173298290711182042059834930689449960042086649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanH0) + ((q11EdgeS001G015082P06AtanDown * q11EdgeS001G015082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G015082P06AtanUp - q11EdgeS001G015082P06AtanDown)) = q11EdgeS001G015082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8370925347fdc6ce : q11EdgeS001G015082P06AtanShifted.lo = N3.frac (10721714061179619296562201594889414446359851520287661845743774790985970157744854459254646840639730884502322266842330816217802845299232734889140284180122090651399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a73a6bff21feb024 : q11EdgeS001G015082P06AtanShifted.hi = N3.frac (10721714061320259288108280830431423303805895470302553711966412074163123973116055179312039552686482079997270186847790173298290711182042059834930689449960042086649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P06AtanShifted_exact : atanS q11EdgeS001G015082P06AtanReduced = q11EdgeS001G015082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G015082P06AtanReduced q11EdgeS001G015082P06AtanRatio q11EdgeS001G015082P06AtanIndex q11EdgeS001G015082P06AtanSeries q11EdgeS001G015082P06AtanShifted
    q11EdgeS001G015082P06AtanIndex_exact q11EdgeS001G015082P06AtanRatio_exact q11EdgeS001G015082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P06AtanSeries.lo = N3.frac (10721714061179619296562201594889414446359851520287661845743774790985970157744854459254646840639730884502322266842330816217802845299232734889140284180122090651399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5bd22e0776c70db
  have hBridge5 : q11EdgeS001G015082P06AtanSeries.hi = N3.frac (10721714061320259288108280830431423303805895470302553711966412074163123973116055179312039552686482079997270186847790173298290711182042059834930689449960042086649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e90f6001698c485d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10721714061179619296562201594889414446359851520287661845743774790985970157744854459254646840639730884502322266842330816217802845299232734889140284180122090651399 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10721714061179619296562201594889414446359851520287661845743774790985970157744854459254646840639730884502322266842330816217802845299232734889140284180122090651399 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G015082P06AtanSeries.lo) = N3.frac (10721714061179619296562201594889414446359851520287661845743774790985970157744854459254646840639730884502322266842330816217802845299232734889140284180122090651399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10721714061320259288108280830431423303805895470302553711966412074163123973116055179312039552686482079997270186847790173298290711182042059834930689449960042086649 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10721714061320259288108280830431423303805895470302553711966412074163123973116055179312039552686482079997270186847790173298290711182042059834930689449960042086649 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G015082P06AtanSeries.hi) = N3.frac (10721714061320259288108280830431423303805895470302553711966412074163123973116055179312039552686482079997270186847790173298290711182042059834930689449960042086649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G015082P06AtanShifted.lo = N3.frac (10721714061179619296562201594889414446359851520287661845743774790985970157744854459254646840639730884502322266842330816217802845299232734889140284180122090651399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8370925347fdc6ce
  have hBridge17 : q11EdgeS001G015082P06AtanShifted.hi = N3.frac (10721714061320259288108280830431423303805895470302553711966412074163123973116055179312039552686482079997270186847790173298290711182042059834930689449960042086649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a73a6bff21feb024
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (10721714061179619296562201594889414446359851520287661845743774790985970157744854459254646840639730884502322266842330816217802845299232734889140284180122090651399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10721714061179619296562201594889414446359851520287661845743774790985970157744854459254646840639730884502322266842330816217802845299232734889140284180122090651399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G015082P06AtanSeries.lo) = q11EdgeS001G015082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (10721714061320259288108280830431423303805895470302553711966412074163123973116055179312039552686482079997270186847790173298290711182042059834930689449960042086649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10721714061320259288108280830431423303805895470302553711966412074163123973116055179312039552686482079997270186847790173298290711182042059834930689449960042086649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G015082P06AtanSeries.hi) = q11EdgeS001G015082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G015082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5e372087e2943944 : q11EdgeS001G015082P06AtanPositive.lo = N3.frac (4427774129129441852575780385759247917555360297254796686395091635428763162184671822005179907788602613730004619753407628821272170774784056795140490696192195789629734648333499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f8e16c967a7c24b5 : q11EdgeS001G015082P06AtanPositive.hi = N3.frac (4427774129132124347546467131632574546125429481629633517676799238233224484888732085378648777833065194175572698129022699319793377568557373427821303629989193660772951597051249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P06AtanPositive_exact : atanP q11EdgeS001G015082P06AtanMagnitude = q11EdgeS001G015082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G015082P06AtanMagnitude q11EdgeS001G015082P06AtanReduced q11EdgeS001G015082P06AtanShifted q11EdgeS001G015082P06AtanPositive
    q11EdgeS001G015082P06AtanReduced_exact q11EdgeS001G015082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P06AtanMagnitude = N3.frac (2340522134462746990147) (162565943550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (162565943550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162565943549999999999 rfl
  have hInt7 : (1 : Int) * 162565943550000000000 < (2340522134462746990147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2177956190912746990146 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G015082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G015082P06AtanShifted.lo = N3.frac (10721714061179619296562201594889414446359851520287661845743774790985970157744854459254646840639730884502322266842330816217802845299232734889140284180122090651399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8370925347fdc6ce
  have hBridge24 : q11EdgeS001G015082P06AtanShifted.hi = N3.frac (10721714061320259288108280830431423303805895470302553711966412074163123973116055179312039552686482079997270186847790173298290711182042059834930689449960042086649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a73a6bff21feb024
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10721714061320259288108280830431423303805895470302553711966412074163123973116055179312039552686482079997270186847790173298290711182042059834930689449960042086649 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4427774129129441852575780385759247917555360297254796686395091635428763162184671822005179907788602613730004619753407628821272170774784056795140490696192195789629734648333499307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082P06AtanShifted.hi) = N3.frac (4427774129129441852575780385759247917555360297254796686395091635428763162184671822005179907788602613730004619753407628821272170774784056795140490696192195789629734648333499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10721714061179619296562201594889414446359851520287661845743774790985970157744854459254646840639730884502322266842330816217802845299232734889140284180122090651399 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4427774129132124347546467131632574546125429481629633517676799238233224484888732085378648777833065194175572698129022699319793377568557373427821303629989193660772951597051249749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082P06AtanShifted.lo) = N3.frac (4427774129132124347546467131632574546125429481629633517676799238233224484888732085378648777833065194175572698129022699319793377568557373427821303629989193660772951597051249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G015082P06AtanPositive.lo = N3.frac (4427774129129441852575780385759247917555360297254796686395091635428763162184671822005179907788602613730004619753407628821272170774784056795140490696192195789629734648333499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e372087e2943944
  have hBridge46 : q11EdgeS001G015082P06AtanPositive.hi = N3.frac (4427774129132124347546467131632574546125429481629633517676799238233224484888732085378648777833065194175572698129022699319793377568557373427821303629989193660772951597051249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8e16c967a7c24b5
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4427774129129441852575780385759247917555360297254796686395091635428763162184671822005179907788602613730004619753407628821272170774784056795140490696192195789629734648333499307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4427774129129441852575780385759247917555360297254796686395091635428763162184671822005179907788602613730004619753407628821272170774784056795140490696192195789629734648333499307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082P06AtanShifted.hi) = q11EdgeS001G015082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4427774129132124347546467131632574546125429481629633517676799238233224484888732085378648777833065194175572698129022699319793377568557373427821303629989193660772951597051249749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4427774129132124347546467131632574546125429481629633517676799238233224484888732085378648777833065194175572698129022699319793377568557373427821303629989193660772951597051249749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082P06AtanShifted.lo) = q11EdgeS001G015082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G015082P06AtanValue_exact : atanI q11EdgeS001G015082P06AtanArgument = q11EdgeS001G015082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G015082P06AtanArgument q11EdgeS001G015082P06AtanMagnitude q11EdgeS001G015082P06AtanPositive q11EdgeS001G015082P06AtanValue
    q11EdgeS001G015082P06AtanMagnitude_exact q11EdgeS001G015082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P06AtanArgument = N3.frac (2340522134462746990147) (162565943550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (162565943550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162565943549999999999 rfl
  have hInt7 : (0 : Int) * 162565943550000000000 ≤ (2340522134462746990147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2340522134462746990147 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G015082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082P06AtanPositive.lo = N3.frac (4427774129129441852575780385759247917555360297254796686395091635428763162184671822005179907788602613730004619753407628821272170774784056795140490696192195789629734648333499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e372087e2943944
  have hBridge10 : q11EdgeS001G015082P06AtanPositive.hi = N3.frac (4427774129132124347546467131632574546125429481629633517676799238233224484888732085378648777833065194175572698129022699319793377568557373427821303629989193660772951597051249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8e16c967a7c24b5
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1650862361626 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4427774129129441852575780385759247917555360297254796686395091635428763162184671822005179907788602613730004619753407628821272170774784056795140490696192195789629734648333499307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 831938076636958303890173366251783182837290393237791319999437145149485341489551825257282329309242711922182157188874052544564952809845808151949440553727965120112748749737951232 rfl
  have hInt13 : (4427774129129441852575780385759247917555360297254796686395091635428763162184671822005179907788602613730004619753407628821272170774784056795140490696192195789629734648333499307 : Int) * 1099511627776 < ((1650862361626 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2117059522016675906804709231620200893394682426042405748846060048368321595691419481237055696867164343255051656541644815427638873612342342449794229951540873279887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G015082P06AtanPositive.lo) = N3.frac (1650862361626) 1099511627776 := root129_rdn_cert (1650862361626 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1650862361628 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4427774129132124347546467131632574546125429481629633517676799238233224484888732085378648777833065194175572698129022699319793377568557373427821303629989193660772951597051249749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 832374889704041452965102847582715291518826870905797023562071512807004510470610833013401623960740876541820452484403067249970438340793365032297023691144292025878453218101428223 rfl
  have hInt17 : (4427774129132124347546467131632574546125429481629633517676799238233224484888732085378648777833065194175572698129022699319793377568557373427821303629989193660772951597051249749 : Int) * 1099511627776 ≤ (1650862361628 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2116622708949592757729779750289268784713145948374400045283425680710802426710360473480936402215666178635413361246115800722233388081394785569446646814124546374121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G015082P06AtanPositive.hi) = N3.frac (1650862361628) 1099511627776 := root129_rup_cert (1650862361628 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G015082P06AtanValue.lo = N3.frac (825431180813) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G015082P06AtanValue.hi = N3.frac (412715590407) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1650862361626 : Int) * 549755813888 = (825431180813 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G015082P06AtanPositive.lo) = q11EdgeS001G015082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1650862361628 : Int) * 274877906944 = (412715590407 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G015082P06AtanPositive.hi) = q11EdgeS001G015082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G015082P06 : EV := ⟨⟨((-856281373939 : Rat) / 1099511627776), ((-53517585871 : Rat) / 68719476736)⟩, ⟨((373990284473 : Rat) / 1099511627776), ((186995142237 : Rat) / 549755813888)⟩, ⟨((825431180813 : Rat) / 549755813888), ((412715590407 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G015082P06AtU_exact : edge q11EdgeS001G015082P06U q11EdgeS001G015082Y = q11EdgeS001G015082P06 := by
  refine q11Edge082_exact q11EdgeS001G015082P06U q11EdgeS001G015082Y q11EdgeS001G015082P06LogArgument q11EdgeS001G015082P06AtanArgument q11EdgeS001G015082P06LogValue q11EdgeS001G015082P06AtanValue q11EdgeS001G015082P06
    q11EdgeS001G015082P06LogArgument_exact q11EdgeS001G015082P06AtanArgument_exact q11EdgeS001G015082P06LogValue_exact q11EdgeS001G015082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P06U = N3.frac (7021566403388240970441) (5009071115120639045000) := rfl
  have hBridge5 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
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
  have hInt17 : 0 < (5009071115120639045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5009071115120639044999 rfl
  have hInt18 : (0 : Int) * 5009071115120639045000 ≤ (7021566403388240970441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7021566403388240970441 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G015082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001814223024127809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001814223024127808 rfl
  have hInt22 : (0 : Int) * 1001814223024127809 ≤ (97539566130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97539566130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G015082P06LogValue.lo = N3.frac (373990284473) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G015082P06LogValue.hi = N3.frac (186995142237) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (373990284473 : Int) * (1099511627776 : Int) = (373990284473 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P06LogValue.lo) = N3.frac (373990284473) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (186995142237 : Int) * (549755813888 : Int) = (186995142237 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P06LogValue.hi) = N3.frac (186995142237) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G015082P06AtanValue.lo = N3.frac (825431180813) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G015082P06AtanValue.hi = N3.frac (412715590407) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((373990284473 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-725521343303 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P06LogValue.lo) - (1 : Rat)) = N3.frac (-725521343303) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5507531935432037322981292113920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7021566403388240970441 : Int) * (-725521343303 : Int) * (5507531935432037322981292113920000 : Int) = (-5094296289077450959508614636306623 : Int) * 5009071115120639045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P06LogValue.lo) - (1 : Rat))) = N3.frac (-5094296289077450959508614636306623) (5507531935432037322981292113920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4302759324556279158579134464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (97539566130000000 : Int) * (825431180813 : Int) * (4302759324556279158579134464 : Int) = (629001556614637505185078125 : Int) * 1001814223024127809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G015082Y * q11EdgeS001G015082P06AtanValue.lo) = N3.frac (629001556614637505185078125) (4302759324556279158579134464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5507531935432037322981292113920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4302759324556279158579134464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5507531935432037322981292113920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5094296289077450959508614636306623 : Int) * 4302759324556279158579134464 + (629001556614637505185078125 : Int) * 5507531935432037322981292113920000) * (5507531935432037322981292113920000 : Int) = (-4289174296610714952871714636306623 : Int) * 5507531935432037322981292113920000 * 4302759324556279158579134464 := rfl
  have hBridge57 : ((q11EdgeS001G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P06AtanValue.lo)) = N3.frac (-4289174296610714952871714636306623) (5507531935432037322981292113920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((186995142237 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-362760671651 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P06LogValue.hi) - (1 : Rat)) = N3.frac (-362760671651) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2753765967716018661490646056960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7021566403388240970441 : Int) * (-362760671651 : Int) * (2753765967716018661490646056960000 : Int) = (-2547148144535214696552613197668091 : Int) * 5009071115120639045000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2547148144535214696552613197668091) (2753765967716018661490646056960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2151379662278139579289567232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (97539566130000000 : Int) * (412715590407 : Int) * (2151379662278139579289567232 : Int) = (314500778307699766522734375 : Int) * 1001814223024127809 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G015082Y * q11EdgeS001G015082P06AtanValue.hi) = N3.frac (314500778307699766522734375) (2151379662278139579289567232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2753765967716018661490646056960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2151379662278139579289567232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (37722821475561899472474603520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2547148144535214696552613197668091 : Int) * 2151379662278139579289567232 + (314500778307699766522734375 : Int) * 2753765967716018661490646056960000) * (37722821475561899472474603520000 : Int) = (-29377906141114506786349495858467 : Int) * 2753765967716018661490646056960000 * 2151379662278139579289567232 := rfl
  have hBridge77 : ((q11EdgeS001G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P06AtanValue.hi)) = N3.frac (-29377906141114506786349495858467) (37722821475561899472474603520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5507531935432037322981292113920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-856281373939 : Int) * 5507531935432037322981292113920000 ≤ (-4289174296610714952871714636306623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3237716845226225427264423751319552 rfl
  have hInt80 : (-4289174296610714952871714636306623 : Int) * 1099511627776 < ((-856281373939 : Int)+1) * 5507531935432037322981292113920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2269815090205811895716868362600447 rfl
  have hBridge81 : (rdn ((q11EdgeS001G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P06AtanValue.lo))) = N3.frac (-856281373939) 1099511627776 := root129_rdn_cert (-856281373939 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (37722821475561899472474603520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-856281373936 : Int)-1) * 37722821475561899472474603520000 < (-29377906141114506786349495858467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6954833913496167264914776260607 rfl
  have hInt84 : (-29377906141114506786349495858467 : Int) * 1099511627776 ≤ (-856281373936 : Int) * 37722821475561899472474603520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30767987562065732207559827259392 rfl
  have hBridge85 : (rup ((q11EdgeS001G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P06AtanValue.hi))) = N3.frac (-856281373936) 1099511627776 := root129_rup_cert (-856281373936 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G015082P06.g.lo = N3.frac (-856281373939) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-856281373939 : Int) * 1099511627776 = (-856281373939 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P06AtanValue.lo))) = q11EdgeS001G015082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G015082P06.g.hi = N3.frac (-53517585871) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-856281373936 : Int) * 68719476736 = (-53517585871 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P06AtanValue.hi))) = q11EdgeS001G015082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G015082P06.l.lo = N3.frac (373990284473) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (373990284473 : Int) * 1099511627776 = (373990284473 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P06LogValue.lo) = q11EdgeS001G015082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G015082P06.l.hi = N3.frac (186995142237) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (186995142237 : Int) * 549755813888 = (186995142237 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P06LogValue.hi) = q11EdgeS001G015082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G015082P06.a.lo = N3.frac (825431180813) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (825431180813 : Int) * 549755813888 = (825431180813 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G015082P06AtanValue.lo = q11EdgeS001G015082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G015082P06.a.hi = N3.frac (412715590407) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (412715590407 : Int) * 274877906944 = (412715590407 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G015082P06AtanValue.hi = q11EdgeS001G015082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G015082P06_exact : edge (q11EdgeS001G015082X - pinnedEdge 6) q11EdgeS001G015082Y = q11EdgeS001G015082P06 := by
  rw [q11EdgeS001G015082P06U_exact]
  exact q11EdgeS001G015082P06AtU_exact

end Li2Lean.P0.Q11Data
end
