/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G004.Coordinates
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
def q11EdgeS003G004082F01U : Rat := ((4898479027301885475941 : Rat) / 1261467645059924045000)
def q11EdgeS003G004082F01LogArgument : Rat := ((24070268627739860679477563019398124089835481 : Rat) / 1591300619533030512853638941169162025000000)
def q11EdgeS003G004082F01AtanArgument : Rat := ((4898479027301885475941 : Rat) / 274174847175000000000)
theorem q11EdgeS003G004082F01U_exact : q11EdgeS003G004082X + frequencyEdge 1 = q11EdgeS003G004082F01U := by
  have hBridge1 : q11EdgeS003G004082X = N3.frac (3006277559711999408441) (1261467645059924045000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006277559711999408441 : Int) * 2 + (3 : Int) * 1261467645059924045000) * (1261467645059924045000 : Int) = (4898479027301885475941 : Int) * 1261467645059924045000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G004082X + frequencyEdge 1) = N3.frac (4898479027301885475941) (1261467645059924045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G004082F01U = N3.frac (4898479027301885475941) (1261467645059924045000) := rfl
  have hInt9 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4898479027301885475941 : Int) * 1261467645059924045000 = (4898479027301885475941 : Int) * 1261467645059924045000 := rfl
  have hBridge12 : (q11EdgeS003G004082X + frequencyEdge 1) = q11EdgeS003G004082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G004082F01LogArgument_exact : q11EdgeS003G004082F01U ^ 2 + q11EdgeS003G004082Y ^ 2 = q11EdgeS003G004082F01LogArgument := by
  have hBridge1 : q11EdgeS003G004082F01U = N3.frac (4898479027301885475941) (1261467645059924045000) := rfl
  have hInt2 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4898479027301885475941 : Int) * (4898479027301885475941 : Int) * (1591300619533030512853638941169162025000000 : Int) = (23995096780916426073996938019398124089835481 : Int) * 1261467645059924045000 * 1261467645059924045000 := rfl
  have hBridge6 : (q11EdgeS003G004082F01U * q11EdgeS003G004082F01U) = N3.frac (23995096780916426073996938019398124089835481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F01U ^ 2) = (q11EdgeS003G004082F01U * q11EdgeS003G004082F01U) := pow_two q11EdgeS003G004082F01U
  have hBridge8 : (q11EdgeS003G004082F01U ^ 2) = N3.frac (23995096780916426073996938019398124089835481) (1591300619533030512853638941169162025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt10 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63652024781321220514145557646766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54834969435000000 : Int) * (54834969435000000 : Int) * (63652024781321220514145557646766481 : Int) = (3006873872937384219225000000000000 : Int) * 252293529011984809 * 252293529011984809 := rfl
  have hBridge14 : (q11EdgeS003G004082Y * q11EdgeS003G004082Y) = N3.frac (3006873872937384219225000000000000) (63652024781321220514145557646766481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G004082Y ^ 2) = (q11EdgeS003G004082Y * q11EdgeS003G004082Y) := pow_two q11EdgeS003G004082Y
  have hBridge16 : (q11EdgeS003G004082Y ^ 2) = N3.frac (3006873872937384219225000000000000) (63652024781321220514145557646766481) := hBridge15.trans hBridge14
  have hInt17 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63652024781321220514145557646766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23995096780916426073996938019398124089835481 : Int) * 63652024781321220514145557646766481 + (3006873872937384219225000000000000 : Int) * 1591300619533030512853638941169162025000000) * (1591300619533030512853638941169162025000000 : Int) = (24070268627739860679477563019398124089835481 : Int) * 1591300619533030512853638941169162025000000 * 63652024781321220514145557646766481 := rfl
  have hBridge21 : ((q11EdgeS003G004082F01U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = N3.frac (24070268627739860679477563019398124089835481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G004082F01LogArgument = N3.frac (24070268627739860679477563019398124089835481) (1591300619533030512853638941169162025000000) := rfl
  have hInt23 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24070268627739860679477563019398124089835481 : Int) * 1591300619533030512853638941169162025000000 = (24070268627739860679477563019398124089835481 : Int) * 1591300619533030512853638941169162025000000 := rfl
  have hBridge26 : ((q11EdgeS003G004082F01U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = q11EdgeS003G004082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G004082F01AtanArgument_exact : q11EdgeS003G004082F01U / q11EdgeS003G004082Y = q11EdgeS003G004082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G004082F01U = N3.frac (4898479027301885475941) (1261467645059924045000) := rfl
  have hBridge2 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (54834969435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4898479027301885475941 : Int) * 252293529011984809 * (274174847175000000000 : Int) = (4898479027301885475941 : Int) * 1261467645059924045000 * (54834969435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G004082F01U / q11EdgeS003G004082Y) = N3.frac (4898479027301885475941) (274174847175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G004082F01AtanArgument = N3.frac (4898479027301885475941) (274174847175000000000) := rfl
  have hInt10 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4898479027301885475941 : Int) * 274174847175000000000 = (4898479027301885475941 : Int) * 274174847175000000000 := rfl
  have hBridge13 : (q11EdgeS003G004082F01U / q11EdgeS003G004082Y) = q11EdgeS003G004082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G004082F01LogK : Int := 4
def q11EdgeS003G004082F01LogDown : Rat := ((519730918435 : Rat) / 549755813888)
def q11EdgeS003G004082F01LogUp : Rat := ((1039461836871 : Rat) / 1099511627776)
def q11EdgeS003G004082F01LogY : Rat := ((-30024895453 : Rat) / 1069486732323)
theorem q11EdgeS003G004082F01LogK_exact : logRed q11EdgeS003G004082F01LogArgument = q11EdgeS003G004082F01LogK := by
  have hBridge1 : q11EdgeS003G004082F01LogArgument = N3.frac (24070268627739860679477563019398124089835481) (1591300619533030512853638941169162025000000) := rfl
  have hInt2 : (1591300619533030512853638941169162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (240064128304087827668902246470973650762921 : Int) * 24070268627739860679477563019398124089835481 + (-3631248543005836466716777782615219862130201 : Int) * 1591300619533030512853638941169162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G004082F01LogArgument.num = (24070268627739860679477563019398124089835481 : Int) ∧ q11EdgeS003G004082F01LogArgument.den = (1591300619533030512853638941169162025000000 : Nat) := N3.canonical hInt2 (240064128304087827668902246470973650762921) (-3631248543005836466716777782615219862130201) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 24070268627739860679477563019398124089835481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (24070268627739860679477563019398124089835481 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 24070268627739860679477563019398124089835481 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1591300619533030512853638941169162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1591300619533030512853638941169162025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1591300619533030512853638941169162025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25460809912528488205658223058706592400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24070268627739860679477563019398124089835481 : Int) * 1 * (25460809912528488205658223058706592400000000 : Int) = (24070268627739860679477563019398124089835481 : Int) * 1591300619533030512853638941169162025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G004082F01LogArgument / pow2z (4 : Int)) = N3.frac (24070268627739860679477563019398124089835481) (25460809912528488205658223058706592400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25460809912528488205658223058706592400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25460809912528488205658223058706592399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (24070268627739860679477563019398124089835481 : Int) * 3 ≤ (4 : Int) * 25460809912528488205658223058706592400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29632433766894370784200203176631997330493557 rfl
  have hBridge42 : (q11EdgeS003G004082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25460809912528488205658223058706592400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25460809912528488205658223058706592399999999 rfl
  have hInt45 : (2 : Int) * 25460809912528488205658223058706592400000000 ≤ (24070268627739860679477563019398124089835481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21289186058162605627116242940781187469506443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G004082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G004082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G004082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 24070268627739860679477563019398124089835481 : Int) - (Nat.log2 1591300619533030512853638941169162025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G004082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G004082F01LogDown_exact : rdn (q11EdgeS003G004082F01LogArgument / pow2z q11EdgeS003G004082F01LogK) = q11EdgeS003G004082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G004082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G004082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F01LogArgument = N3.frac (24070268627739860679477563019398124089835481) (1591300619533030512853638941169162025000000) := rfl
  have hInt10 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25460809912528488205658223058706592400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24070268627739860679477563019398124089835481 : Int) * 1 * (25460809912528488205658223058706592400000000 : Int) = (24070268627739860679477563019398124089835481 : Int) * 1591300619533030512853638941169162025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F01LogArgument / pow2z q11EdgeS003G004082F01LogK) = N3.frac (24070268627739860679477563019398124089835481) (25460809912528488205658223058706592400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25460809912528488205658223058706592400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1039461836870 : Int) * 25460809912528488205658223058706592400000000 ≤ (24070268627739860679477563019398124089835481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17073627114205844704708499333466382349920256 rfl
  have hInt18 : (24070268627739860679477563019398124089835481 : Int) * 1099511627776 < ((1039461836870 : Int)+1) * 25460809912528488205658223058706592400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8387182798322643500949723725240210050079743 rfl
  have hBridge19 : (rdn (q11EdgeS003G004082F01LogArgument / pow2z q11EdgeS003G004082F01LogK)) = N3.frac (1039461836870) 1099511627776 := root129_rdn_cert (1039461836870 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082F01LogDown = N3.frac (519730918435) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1039461836870 : Int) * 549755813888 = (519730918435 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G004082F01LogArgument / pow2z q11EdgeS003G004082F01LogK)) = q11EdgeS003G004082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082F01LogUp_exact : rup (q11EdgeS003G004082F01LogArgument / pow2z q11EdgeS003G004082F01LogK) = q11EdgeS003G004082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G004082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G004082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F01LogArgument = N3.frac (24070268627739860679477563019398124089835481) (1591300619533030512853638941169162025000000) := rfl
  have hInt10 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25460809912528488205658223058706592400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24070268627739860679477563019398124089835481 : Int) * 1 * (25460809912528488205658223058706592400000000 : Int) = (24070268627739860679477563019398124089835481 : Int) * 1591300619533030512853638941169162025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F01LogArgument / pow2z q11EdgeS003G004082F01LogK) = N3.frac (24070268627739860679477563019398124089835481) (25460809912528488205658223058706592400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25460809912528488205658223058706592400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1039461836871 : Int)-1) * 25460809912528488205658223058706592400000000 < (24070268627739860679477563019398124089835481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17073627114205844704708499333466382349920255 rfl
  have hInt18 : (24070268627739860679477563019398124089835481 : Int) * 1099511627776 ≤ (1039461836871 : Int) * 25460809912528488205658223058706592400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8387182798322643500949723725240210050079744 rfl
  have hBridge19 : (rup (q11EdgeS003G004082F01LogArgument / pow2z q11EdgeS003G004082F01LogK)) = N3.frac (1039461836871) 1099511627776 := root129_rup_cert (1039461836871 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082F01LogUp = N3.frac (1039461836871) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1039461836871 : Int) * 1099511627776 = (1039461836871 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G004082F01LogArgument / pow2z q11EdgeS003G004082F01LogK)) = q11EdgeS003G004082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082F01LogY_exact : logCoordinate q11EdgeS003G004082F01LogDown = q11EdgeS003G004082F01LogY := by
  have hBridge1 : q11EdgeS003G004082F01LogDown = N3.frac (519730918435) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((519730918435 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-30024895453 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G004082F01LogDown - (1 : Rat)) = N3.frac (-30024895453) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((519730918435 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1069486732323 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G004082F01LogDown + (1 : Rat)) = N3.frac (1069486732323) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-30024895453 : Int) * 549755813888 * (1069486732323 : Int) = (-30024895453 : Int) * 549755813888 * (1069486732323 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G004082F01LogDown - (1 : Rat)) / (q11EdgeS003G004082F01LogDown + (1 : Rat))) = N3.frac (-30024895453) (1069486732323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G004082F01LogDown = ((q11EdgeS003G004082F01LogDown - (1 : Rat)) / (q11EdgeS003G004082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G004082F01LogDown = N3.frac (-30024895453) (1069486732323) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G004082F01LogY = N3.frac (-30024895453) (1069486732323) := rfl
  have hInt23 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-30024895453 : Int) * 1069486732323 = (-30024895453 : Int) * 1069486732323 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G004082F01LogDown = q11EdgeS003G004082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G004082F01LogH0 : Rat := ((107703753324459572771952253525157167028637405734075118193072495830615423099390085989734535361340734033573368213356634347444 : Rat) / 107675451587219069162737464786028131279480892990231733247003543797602541407835264059399188279699788310085458590390924695695)
def q11EdgeS003G004082F01LogH1 : Rat := ((31394248156774060582687648059801877976163732183267244032722140041558436348282567989950017345096061 : Rat) / 94138202037850164596486949768132406154772172202125090045381033846994142920428606139890211800354455)
def q11EdgeS003G004082F01LogH2 : Rat := ((16469850909971612489906110078547134822340529121098153130157083460947496864 : Rat) / 82302892184675122878113072891756547957585062012249865450906768922029260895)
def q11EdgeS003G004082F01LogH3 : Rat := ((14399937498163285362866405004432477897019339794151 : Rat) / 100737769380110098522320889329781465824821642350557)
def q11EdgeS003G004082F01LogH4 : Rat := ((1398881558431875889268500 : Rat) / 12581820576764210782739619)
def q11EdgeS003G004082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082F01LogP1 : Rat := ((901494346963580075209 : Rat) / 1143801870614928252976329)
def q11EdgeS003G004082F01LogP2 : Rat := ((812692057607291696366823097967782096393681 : Rat) / 1308282719222209071718453108178980075647034316241)
def q11EdgeS003G004082F01LogP3 : Rat := ((732637295755173626638430858172104242851124259129572825652354329 : Rat) / 1496416221539547688692964961668300871956092036586361190016486707673259289)
def q11EdgeS003G004082F01LogP4 : Rat := ((660468380497973525207548984561192362020122057941023097923119377400262062825736729761 : Rat) / 1711603673415457538117944541238771020995857676402274364461473342672620780371429202543458396370081)
def q11EdgeS003G004082F01LogP5 : Rat := ((595408511367113969185697644391537113257550489521782291995267353792541969930928218558004312429938088595049 : Rat) / 1957735483403983075686135723382329659626925327095122422672791705410955298324277528352712514176359787456099247098016812649)
def q11EdgeS003G004082F01LogP6 : Rat := ((536757407131453751721727060321718362520774876749244231757168325566882358299913802331225990072508892898669834044585020565040241 : Rat) / 2239261508086696668017533822824097922953561401438049392711097797547178539883878239529669678417779335465158461813065515283091326718820716224785521)
theorem q11EdgeS003G004082F01LogH6_exact : hsum (q11EdgeS003G004082F01LogY ^ 2) 6 0 = q11EdgeS003G004082F01LogH6 := by
  have hBridge1 : q11EdgeS003G004082F01LogY = N3.frac (-30024895453) (1069486732323) := rfl
  have hInt2 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30024895453 : Int) * (-30024895453 : Int) * (1143801870614928252976329 : Int) = (901494346963580075209 : Int) * 1069486732323 * 1069486732323 := rfl
  have hBridge6 : (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) = N3.frac (901494346963580075209) (1143801870614928252976329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F01LogY ^ 2) = (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) := pow_two q11EdgeS003G004082F01LogY
  have hBridge8 : (q11EdgeS003G004082F01LogY ^ 2) = N3.frac (901494346963580075209) (1143801870614928252976329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G004082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G004082F01LogH5_exact : hsum (q11EdgeS003G004082F01LogY ^ 2) 5 1 = q11EdgeS003G004082F01LogH5 := by
  have hBridge1 : q11EdgeS003G004082F01LogY = N3.frac (-30024895453) (1069486732323) := rfl
  have hInt2 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30024895453 : Int) * (-30024895453 : Int) * (1143801870614928252976329 : Int) = (901494346963580075209 : Int) * 1069486732323 * 1069486732323 := rfl
  have hBridge6 : (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) = N3.frac (901494346963580075209) (1143801870614928252976329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F01LogY ^ 2) = (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) := pow_two q11EdgeS003G004082F01LogY
  have hBridge8 : (q11EdgeS003G004082F01LogY ^ 2) = N3.frac (901494346963580075209) (1143801870614928252976329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (901494346963580075209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1143801870614928252976329 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G004082F01LogY ^ 2) * q11EdgeS003G004082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082F01LogY ^ 2) * q11EdgeS003G004082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082F01LogY ^ 2) * q11EdgeS003G004082F01LogH6)) = q11EdgeS003G004082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F01LogY ^ 2) 5 0 q11EdgeS003G004082F01LogH6 q11EdgeS003G004082F01LogH5 q11EdgeS003G004082F01LogH6_exact hBridge32
theorem q11EdgeS003G004082F01LogH4_exact : hsum (q11EdgeS003G004082F01LogY ^ 2) 4 2 = q11EdgeS003G004082F01LogH4 := by
  have hBridge1 : q11EdgeS003G004082F01LogY = N3.frac (-30024895453) (1069486732323) := rfl
  have hInt2 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30024895453 : Int) * (-30024895453 : Int) * (1143801870614928252976329 : Int) = (901494346963580075209 : Int) * 1069486732323 * 1069486732323 := rfl
  have hBridge6 : (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) = N3.frac (901494346963580075209) (1143801870614928252976329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F01LogY ^ 2) = (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) := pow_two q11EdgeS003G004082F01LogY
  have hBridge8 : (q11EdgeS003G004082F01LogY ^ 2) = N3.frac (901494346963580075209) (1143801870614928252976329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F01LogH4 = N3.frac (1398881558431875889268500) (12581820576764210782739619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12581820576764210782739619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (901494346963580075209 : Int) * (1 : Int) * (12581820576764210782739619 : Int) = (901494346963580075209 : Int) * 1143801870614928252976329 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G004082F01LogY ^ 2) * q11EdgeS003G004082F01LogH5) = N3.frac (901494346963580075209) (12581820576764210782739619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12581820576764210782739619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12581820576764210782739619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12581820576764210782739619 + (901494346963580075209 : Int) * 9) * (12581820576764210782739619 : Int) = (1398881558431875889268500 : Int) * 9 * 12581820576764210782739619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082F01LogY ^ 2) * q11EdgeS003G004082F01LogH5)) = N3.frac (1398881558431875889268500) (12581820576764210782739619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12581820576764210782739619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12581820576764210782739619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1398881558431875889268500 : Int) * 12581820576764210782739619 = (1398881558431875889268500 : Int) * 12581820576764210782739619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082F01LogY ^ 2) * q11EdgeS003G004082F01LogH5)) = q11EdgeS003G004082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F01LogY ^ 2) 4 1 q11EdgeS003G004082F01LogH5 q11EdgeS003G004082F01LogH4 q11EdgeS003G004082F01LogH5_exact hBridge32
theorem q11EdgeS003G004082F01LogH3_exact : hsum (q11EdgeS003G004082F01LogY ^ 2) 3 3 = q11EdgeS003G004082F01LogH3 := by
  have hBridge1 : q11EdgeS003G004082F01LogY = N3.frac (-30024895453) (1069486732323) := rfl
  have hInt2 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30024895453 : Int) * (-30024895453 : Int) * (1143801870614928252976329 : Int) = (901494346963580075209 : Int) * 1069486732323 * 1069486732323 := rfl
  have hBridge6 : (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) = N3.frac (901494346963580075209) (1143801870614928252976329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F01LogY ^ 2) = (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) := pow_two q11EdgeS003G004082F01LogY
  have hBridge8 : (q11EdgeS003G004082F01LogY ^ 2) = N3.frac (901494346963580075209) (1143801870614928252976329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F01LogH3 = N3.frac (14399937498163285362866405004432477897019339794151) (100737769380110098522320889329781465824821642350557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F01LogH4 = N3.frac (1398881558431875889268500) (12581820576764210782739619) := rfl
  have hInt19 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12581820576764210782739619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14391109911444299788902984189968780832117377478651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (901494346963580075209 : Int) * (1398881558431875889268500 : Int) * (14391109911444299788902984189968780832117377478651 : Int) = (1261083816997939137631544923385294985994616500 : Int) * 1143801870614928252976329 * 12581820576764210782739619 := rfl
  have hBridge23 : ((q11EdgeS003G004082F01LogY ^ 2) * q11EdgeS003G004082F01LogH4) = N3.frac (1261083816997939137631544923385294985994616500) (14391109911444299788902984189968780832117377478651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14391109911444299788902984189968780832117377478651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100737769380110098522320889329781465824821642350557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14391109911444299788902984189968780832117377478651 + (1261083816997939137631544923385294985994616500 : Int) * 7) * (100737769380110098522320889329781465824821642350557 : Int) = (14399937498163285362866405004432477897019339794151 : Int) * 7 * 14391109911444299788902984189968780832117377478651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082F01LogY ^ 2) * q11EdgeS003G004082F01LogH4)) = N3.frac (14399937498163285362866405004432477897019339794151) (100737769380110098522320889329781465824821642350557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100737769380110098522320889329781465824821642350557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100737769380110098522320889329781465824821642350557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14399937498163285362866405004432477897019339794151 : Int) * 100737769380110098522320889329781465824821642350557 = (14399937498163285362866405004432477897019339794151 : Int) * 100737769380110098522320889329781465824821642350557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082F01LogY ^ 2) * q11EdgeS003G004082F01LogH4)) = q11EdgeS003G004082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F01LogY ^ 2) 3 2 q11EdgeS003G004082F01LogH4 q11EdgeS003G004082F01LogH3 q11EdgeS003G004082F01LogH4_exact hBridge32
theorem q11EdgeS003G004082F01LogH2_exact : hsum (q11EdgeS003G004082F01LogY ^ 2) 2 4 = q11EdgeS003G004082F01LogH2 := by
  have hBridge1 : q11EdgeS003G004082F01LogY = N3.frac (-30024895453) (1069486732323) := rfl
  have hInt2 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30024895453 : Int) * (-30024895453 : Int) * (1143801870614928252976329 : Int) = (901494346963580075209 : Int) * 1069486732323 * 1069486732323 := rfl
  have hBridge6 : (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) = N3.frac (901494346963580075209) (1143801870614928252976329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F01LogY ^ 2) = (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) := pow_two q11EdgeS003G004082F01LogY
  have hBridge8 : (q11EdgeS003G004082F01LogY ^ 2) = N3.frac (901494346963580075209) (1143801870614928252976329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F01LogH2 = N3.frac (16469850909971612489906110078547134822340529121098153130157083460947496864) (82302892184675122878113072891756547957585062012249865450906768922029260895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F01LogH3 = N3.frac (14399937498163285362866405004432477897019339794151) (100737769380110098522320889329781465824821642350557) := rfl
  have hInt19 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100737769380110098522320889329781465824821642350557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16460578436935024575622614578351309591517012402449973090181353784405852179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (901494346963580075209 : Int) * (14399937498163285362866405004432477897019339794151 : Int) * (16460578436935024575622614578351309591517012402449973090181353784405852179 : Int) = (1854494607317582856699100039165046164703343729636007995145935308328937 : Int) * 1143801870614928252976329 * 100737769380110098522320889329781465824821642350557 := rfl
  have hBridge23 : ((q11EdgeS003G004082F01LogY ^ 2) * q11EdgeS003G004082F01LogH3) = N3.frac (1854494607317582856699100039165046164703343729636007995145935308328937) (16460578436935024575622614578351309591517012402449973090181353784405852179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16460578436935024575622614578351309591517012402449973090181353784405852179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82302892184675122878113072891756547957585062012249865450906768922029260895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16460578436935024575622614578351309591517012402449973090181353784405852179 + (1854494607317582856699100039165046164703343729636007995145935308328937 : Int) * 5) * (82302892184675122878113072891756547957585062012249865450906768922029260895 : Int) = (16469850909971612489906110078547134822340529121098153130157083460947496864 : Int) * 5 * 16460578436935024575622614578351309591517012402449973090181353784405852179 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082F01LogY ^ 2) * q11EdgeS003G004082F01LogH3)) = N3.frac (16469850909971612489906110078547134822340529121098153130157083460947496864) (82302892184675122878113072891756547957585062012249865450906768922029260895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82302892184675122878113072891756547957585062012249865450906768922029260895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82302892184675122878113072891756547957585062012249865450906768922029260895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16469850909971612489906110078547134822340529121098153130157083460947496864 : Int) * 82302892184675122878113072891756547957585062012249865450906768922029260895 = (16469850909971612489906110078547134822340529121098153130157083460947496864 : Int) * 82302892184675122878113072891756547957585062012249865450906768922029260895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082F01LogY ^ 2) * q11EdgeS003G004082F01LogH3)) = q11EdgeS003G004082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F01LogY ^ 2) 2 3 q11EdgeS003G004082F01LogH3 q11EdgeS003G004082F01LogH2 q11EdgeS003G004082F01LogH3_exact hBridge32
theorem q11EdgeS003G004082F01LogH1_exact : hsum (q11EdgeS003G004082F01LogY ^ 2) 1 5 = q11EdgeS003G004082F01LogH1 := by
  have hBridge1 : q11EdgeS003G004082F01LogY = N3.frac (-30024895453) (1069486732323) := rfl
  have hInt2 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30024895453 : Int) * (-30024895453 : Int) * (1143801870614928252976329 : Int) = (901494346963580075209 : Int) * 1069486732323 * 1069486732323 := rfl
  have hBridge6 : (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) = N3.frac (901494346963580075209) (1143801870614928252976329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F01LogY ^ 2) = (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) := pow_two q11EdgeS003G004082F01LogY
  have hBridge8 : (q11EdgeS003G004082F01LogY ^ 2) = N3.frac (901494346963580075209) (1143801870614928252976329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F01LogH1 = N3.frac (31394248156774060582687648059801877976163732183267244032722140041558436348282567989950017345096061) (94138202037850164596486949768132406154772172202125090045381033846994142920428606139890211800354455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F01LogH2 = N3.frac (16469850909971612489906110078547134822340529121098153130157083460947496864) (82302892184675122878113072891756547957585062012249865450906768922029260895) := rfl
  have hInt19 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82302892184675122878113072891756547957585062012249865450906768922029260895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (94138202037850164596486949768132406154772172202125090045381033846994142920428606139890211800354455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (901494346963580075209 : Int) * (16469850909971612489906110078547134822340529121098153130157083460947496864 : Int) * (94138202037850164596486949768132406154772172202125090045381033846994142920428606139890211800354455 : Int) = (14847477490672383858664803757742591239674782558880684261795425893722041473032609986613411644576 : Int) * 1143801870614928252976329 * 82302892184675122878113072891756547957585062012249865450906768922029260895 := rfl
  have hBridge23 : ((q11EdgeS003G004082F01LogY ^ 2) * q11EdgeS003G004082F01LogH2) = N3.frac (14847477490672383858664803757742591239674782558880684261795425893722041473032609986613411644576) (94138202037850164596486949768132406154772172202125090045381033846994142920428606139890211800354455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94138202037850164596486949768132406154772172202125090045381033846994142920428606139890211800354455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (94138202037850164596486949768132406154772172202125090045381033846994142920428606139890211800354455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 94138202037850164596486949768132406154772172202125090045381033846994142920428606139890211800354455 + (14847477490672383858664803757742591239674782558880684261795425893722041473032609986613411644576 : Int) * 3) * (94138202037850164596486949768132406154772172202125090045381033846994142920428606139890211800354455 : Int) = (31394248156774060582687648059801877976163732183267244032722140041558436348282567989950017345096061 : Int) * 3 * 94138202037850164596486949768132406154772172202125090045381033846994142920428606139890211800354455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082F01LogY ^ 2) * q11EdgeS003G004082F01LogH2)) = N3.frac (31394248156774060582687648059801877976163732183267244032722140041558436348282567989950017345096061) (94138202037850164596486949768132406154772172202125090045381033846994142920428606139890211800354455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94138202037850164596486949768132406154772172202125090045381033846994142920428606139890211800354455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94138202037850164596486949768132406154772172202125090045381033846994142920428606139890211800354455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31394248156774060582687648059801877976163732183267244032722140041558436348282567989950017345096061 : Int) * 94138202037850164596486949768132406154772172202125090045381033846994142920428606139890211800354455 = (31394248156774060582687648059801877976163732183267244032722140041558436348282567989950017345096061 : Int) * 94138202037850164596486949768132406154772172202125090045381033846994142920428606139890211800354455 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082F01LogY ^ 2) * q11EdgeS003G004082F01LogH2)) = q11EdgeS003G004082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F01LogY ^ 2) 1 4 q11EdgeS003G004082F01LogH2 q11EdgeS003G004082F01LogH1 q11EdgeS003G004082F01LogH2_exact hBridge32
theorem q11EdgeS003G004082F01LogH0_exact : hsum (q11EdgeS003G004082F01LogY ^ 2) 0 6 = q11EdgeS003G004082F01LogH0 := by
  have hBridge1 : q11EdgeS003G004082F01LogY = N3.frac (-30024895453) (1069486732323) := rfl
  have hInt2 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30024895453 : Int) * (-30024895453 : Int) * (1143801870614928252976329 : Int) = (901494346963580075209 : Int) * 1069486732323 * 1069486732323 := rfl
  have hBridge6 : (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) = N3.frac (901494346963580075209) (1143801870614928252976329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F01LogY ^ 2) = (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) := pow_two q11EdgeS003G004082F01LogY
  have hBridge8 : (q11EdgeS003G004082F01LogY ^ 2) = N3.frac (901494346963580075209) (1143801870614928252976329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F01LogH0 = N3.frac (107703753324459572771952253525157167028637405734075118193072495830615423099390085989734535361340734033573368213356634347444) (107675451587219069162737464786028131279480892990231733247003543797602541407835264059399188279699788310085458590390924695695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F01LogH1 = N3.frac (31394248156774060582687648059801877976163732183267244032722140041558436348282567989950017345096061) (94138202037850164596486949768132406154772172202125090045381033846994142920428606139890211800354455) := rfl
  have hInt19 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94138202037850164596486949768132406154772172202125090045381033846994142920428606139890211800354455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (107675451587219069162737464786028131279480892990231733247003543797602541407835264059399188279699788310085458590390924695695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (901494346963580075209 : Int) * (31394248156774060582687648059801877976163732183267244032722140041558436348282567989950017345096061 : Int) * (107675451587219069162737464786028131279480892990231733247003543797602541407835264059399188279699788310085458590390924695695 : Int) = (28301737240503609214788739129035749156512743843384946068952033012881691554821930335347081640945723487909622965709651749 : Int) * 1143801870614928252976329 * 94138202037850164596486949768132406154772172202125090045381033846994142920428606139890211800354455 := rfl
  have hBridge23 : ((q11EdgeS003G004082F01LogY ^ 2) * q11EdgeS003G004082F01LogH1) = N3.frac (28301737240503609214788739129035749156512743843384946068952033012881691554821930335347081640945723487909622965709651749) (107675451587219069162737464786028131279480892990231733247003543797602541407835264059399188279699788310085458590390924695695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (107675451587219069162737464786028131279480892990231733247003543797602541407835264059399188279699788310085458590390924695695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (107675451587219069162737464786028131279480892990231733247003543797602541407835264059399188279699788310085458590390924695695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 107675451587219069162737464786028131279480892990231733247003543797602541407835264059399188279699788310085458590390924695695 + (28301737240503609214788739129035749156512743843384946068952033012881691554821930335347081640945723487909622965709651749 : Int) * 1) * (107675451587219069162737464786028131279480892990231733247003543797602541407835264059399188279699788310085458590390924695695 : Int) = (107703753324459572771952253525157167028637405734075118193072495830615423099390085989734535361340734033573368213356634347444 : Int) * 1 * 107675451587219069162737464786028131279480892990231733247003543797602541407835264059399188279699788310085458590390924695695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082F01LogY ^ 2) * q11EdgeS003G004082F01LogH1)) = N3.frac (107703753324459572771952253525157167028637405734075118193072495830615423099390085989734535361340734033573368213356634347444) (107675451587219069162737464786028131279480892990231733247003543797602541407835264059399188279699788310085458590390924695695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (107675451587219069162737464786028131279480892990231733247003543797602541407835264059399188279699788310085458590390924695695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (107675451587219069162737464786028131279480892990231733247003543797602541407835264059399188279699788310085458590390924695695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (107703753324459572771952253525157167028637405734075118193072495830615423099390085989734535361340734033573368213356634347444 : Int) * 107675451587219069162737464786028131279480892990231733247003543797602541407835264059399188279699788310085458590390924695695 = (107703753324459572771952253525157167028637405734075118193072495830615423099390085989734535361340734033573368213356634347444 : Int) * 107675451587219069162737464786028131279480892990231733247003543797602541407835264059399188279699788310085458590390924695695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082F01LogY ^ 2) * q11EdgeS003G004082F01LogH1)) = q11EdgeS003G004082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F01LogY ^ 2) 0 5 q11EdgeS003G004082F01LogH1 q11EdgeS003G004082F01LogH0 q11EdgeS003G004082F01LogH1_exact hBridge32
theorem q11EdgeS003G004082F01LogP0_exact : (q11EdgeS003G004082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G004082F01LogP0 := by
  have hBridge1 : q11EdgeS003G004082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G004082F01LogP1_exact : (q11EdgeS003G004082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G004082F01LogP1 := by
  have hBridge1 : q11EdgeS003G004082F01LogP1 = N3.frac (901494346963580075209) (1143801870614928252976329) := rfl
  have hBridge2 : q11EdgeS003G004082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082F01LogY = N3.frac (-30024895453) (1069486732323) := rfl
  have hInt4 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30024895453 : Int) * (-30024895453 : Int) * (1143801870614928252976329 : Int) = (901494346963580075209 : Int) * 1069486732323 * 1069486732323 := rfl
  have hBridge8 : (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) = N3.frac (901494346963580075209) (1143801870614928252976329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F01LogY ^ 2) = (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) := pow_two q11EdgeS003G004082F01LogY
  have hBridge10 : (q11EdgeS003G004082F01LogY ^ 2) = N3.frac (901494346963580075209) (1143801870614928252976329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (901494346963580075209 : Int) * (1143801870614928252976329 : Int) = (901494346963580075209 : Int) * 1 * 1143801870614928252976329 := rfl
  have hBridge15 : (q11EdgeS003G004082F01LogP0 * (q11EdgeS003G004082F01LogY ^ 2)) = N3.frac (901494346963580075209) (1143801870614928252976329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (901494346963580075209 : Int) * 1143801870614928252976329 = (901494346963580075209 : Int) * 1143801870614928252976329 := rfl
  have hBridge19 : (q11EdgeS003G004082F01LogP0 * (q11EdgeS003G004082F01LogY ^ 2)) = q11EdgeS003G004082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F01LogY ^ 2) 0 q11EdgeS003G004082F01LogP0 q11EdgeS003G004082F01LogP1 q11EdgeS003G004082F01LogP0_exact hBridge19
theorem q11EdgeS003G004082F01LogP2_exact : (q11EdgeS003G004082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G004082F01LogP2 := by
  have hBridge1 : q11EdgeS003G004082F01LogP2 = N3.frac (812692057607291696366823097967782096393681) (1308282719222209071718453108178980075647034316241) := rfl
  have hBridge2 : q11EdgeS003G004082F01LogP1 = N3.frac (901494346963580075209) (1143801870614928252976329) := rfl
  have hBridge3 : q11EdgeS003G004082F01LogY = N3.frac (-30024895453) (1069486732323) := rfl
  have hInt4 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30024895453 : Int) * (-30024895453 : Int) * (1143801870614928252976329 : Int) = (901494346963580075209 : Int) * 1069486732323 * 1069486732323 := rfl
  have hBridge8 : (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) = N3.frac (901494346963580075209) (1143801870614928252976329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F01LogY ^ 2) = (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) := pow_two q11EdgeS003G004082F01LogY
  have hBridge10 : (q11EdgeS003G004082F01LogY ^ 2) = N3.frac (901494346963580075209) (1143801870614928252976329) := hBridge9.trans hBridge8
  have hInt11 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1308282719222209071718453108178980075647034316241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (901494346963580075209 : Int) * (901494346963580075209 : Int) * (1308282719222209071718453108178980075647034316241 : Int) = (812692057607291696366823097967782096393681 : Int) * 1143801870614928252976329 * 1143801870614928252976329 := rfl
  have hBridge15 : (q11EdgeS003G004082F01LogP1 * (q11EdgeS003G004082F01LogY ^ 2)) = N3.frac (812692057607291696366823097967782096393681) (1308282719222209071718453108178980075647034316241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1308282719222209071718453108178980075647034316241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1308282719222209071718453108178980075647034316241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (812692057607291696366823097967782096393681 : Int) * 1308282719222209071718453108178980075647034316241 = (812692057607291696366823097967782096393681 : Int) * 1308282719222209071718453108178980075647034316241 := rfl
  have hBridge19 : (q11EdgeS003G004082F01LogP1 * (q11EdgeS003G004082F01LogY ^ 2)) = q11EdgeS003G004082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F01LogY ^ 2) 1 q11EdgeS003G004082F01LogP1 q11EdgeS003G004082F01LogP2 q11EdgeS003G004082F01LogP1_exact hBridge19
theorem q11EdgeS003G004082F01LogP3_exact : (q11EdgeS003G004082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G004082F01LogP3 := by
  have hBridge1 : q11EdgeS003G004082F01LogP3 = N3.frac (732637295755173626638430858172104242851124259129572825652354329) (1496416221539547688692964961668300871956092036586361190016486707673259289) := rfl
  have hBridge2 : q11EdgeS003G004082F01LogP2 = N3.frac (812692057607291696366823097967782096393681) (1308282719222209071718453108178980075647034316241) := rfl
  have hBridge3 : q11EdgeS003G004082F01LogY = N3.frac (-30024895453) (1069486732323) := rfl
  have hInt4 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30024895453 : Int) * (-30024895453 : Int) * (1143801870614928252976329 : Int) = (901494346963580075209 : Int) * 1069486732323 * 1069486732323 := rfl
  have hBridge8 : (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) = N3.frac (901494346963580075209) (1143801870614928252976329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F01LogY ^ 2) = (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) := pow_two q11EdgeS003G004082F01LogY
  have hBridge10 : (q11EdgeS003G004082F01LogY ^ 2) = N3.frac (901494346963580075209) (1143801870614928252976329) := hBridge9.trans hBridge8
  have hInt11 : (1308282719222209071718453108178980075647034316241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1496416221539547688692964961668300871956092036586361190016486707673259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (812692057607291696366823097967782096393681 : Int) * (901494346963580075209 : Int) * (1496416221539547688692964961668300871956092036586361190016486707673259289 : Int) = (732637295755173626638430858172104242851124259129572825652354329 : Int) * 1308282719222209071718453108178980075647034316241 * 1143801870614928252976329 := rfl
  have hBridge15 : (q11EdgeS003G004082F01LogP2 * (q11EdgeS003G004082F01LogY ^ 2)) = N3.frac (732637295755173626638430858172104242851124259129572825652354329) (1496416221539547688692964961668300871956092036586361190016486707673259289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1496416221539547688692964961668300871956092036586361190016486707673259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1496416221539547688692964961668300871956092036586361190016486707673259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (732637295755173626638430858172104242851124259129572825652354329 : Int) * 1496416221539547688692964961668300871956092036586361190016486707673259289 = (732637295755173626638430858172104242851124259129572825652354329 : Int) * 1496416221539547688692964961668300871956092036586361190016486707673259289 := rfl
  have hBridge19 : (q11EdgeS003G004082F01LogP2 * (q11EdgeS003G004082F01LogY ^ 2)) = q11EdgeS003G004082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F01LogY ^ 2) 2 q11EdgeS003G004082F01LogP2 q11EdgeS003G004082F01LogP3 q11EdgeS003G004082F01LogP2_exact hBridge19
theorem q11EdgeS003G004082F01LogP4_exact : (q11EdgeS003G004082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G004082F01LogP4 := by
  have hBridge1 : q11EdgeS003G004082F01LogP4 = N3.frac (660468380497973525207548984561192362020122057941023097923119377400262062825736729761) (1711603673415457538117944541238771020995857676402274364461473342672620780371429202543458396370081) := rfl
  have hBridge2 : q11EdgeS003G004082F01LogP3 = N3.frac (732637295755173626638430858172104242851124259129572825652354329) (1496416221539547688692964961668300871956092036586361190016486707673259289) := rfl
  have hBridge3 : q11EdgeS003G004082F01LogY = N3.frac (-30024895453) (1069486732323) := rfl
  have hInt4 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30024895453 : Int) * (-30024895453 : Int) * (1143801870614928252976329 : Int) = (901494346963580075209 : Int) * 1069486732323 * 1069486732323 := rfl
  have hBridge8 : (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) = N3.frac (901494346963580075209) (1143801870614928252976329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F01LogY ^ 2) = (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) := pow_two q11EdgeS003G004082F01LogY
  have hBridge10 : (q11EdgeS003G004082F01LogY ^ 2) = N3.frac (901494346963580075209) (1143801870614928252976329) := hBridge9.trans hBridge8
  have hInt11 : (1496416221539547688692964961668300871956092036586361190016486707673259289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1711603673415457538117944541238771020995857676402274364461473342672620780371429202543458396370081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (732637295755173626638430858172104242851124259129572825652354329 : Int) * (901494346963580075209 : Int) * (1711603673415457538117944541238771020995857676402274364461473342672620780371429202543458396370081 : Int) = (660468380497973525207548984561192362020122057941023097923119377400262062825736729761 : Int) * 1496416221539547688692964961668300871956092036586361190016486707673259289 * 1143801870614928252976329 := rfl
  have hBridge15 : (q11EdgeS003G004082F01LogP3 * (q11EdgeS003G004082F01LogY ^ 2)) = N3.frac (660468380497973525207548984561192362020122057941023097923119377400262062825736729761) (1711603673415457538117944541238771020995857676402274364461473342672620780371429202543458396370081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1711603673415457538117944541238771020995857676402274364461473342672620780371429202543458396370081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1711603673415457538117944541238771020995857676402274364461473342672620780371429202543458396370081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (660468380497973525207548984561192362020122057941023097923119377400262062825736729761 : Int) * 1711603673415457538117944541238771020995857676402274364461473342672620780371429202543458396370081 = (660468380497973525207548984561192362020122057941023097923119377400262062825736729761 : Int) * 1711603673415457538117944541238771020995857676402274364461473342672620780371429202543458396370081 := rfl
  have hBridge19 : (q11EdgeS003G004082F01LogP3 * (q11EdgeS003G004082F01LogY ^ 2)) = q11EdgeS003G004082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F01LogY ^ 2) 3 q11EdgeS003G004082F01LogP3 q11EdgeS003G004082F01LogP4 q11EdgeS003G004082F01LogP3_exact hBridge19
theorem q11EdgeS003G004082F01LogP5_exact : (q11EdgeS003G004082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G004082F01LogP5 := by
  have hBridge1 : q11EdgeS003G004082F01LogP5 = N3.frac (595408511367113969185697644391537113257550489521782291995267353792541969930928218558004312429938088595049) (1957735483403983075686135723382329659626925327095122422672791705410955298324277528352712514176359787456099247098016812649) := rfl
  have hBridge2 : q11EdgeS003G004082F01LogP4 = N3.frac (660468380497973525207548984561192362020122057941023097923119377400262062825736729761) (1711603673415457538117944541238771020995857676402274364461473342672620780371429202543458396370081) := rfl
  have hBridge3 : q11EdgeS003G004082F01LogY = N3.frac (-30024895453) (1069486732323) := rfl
  have hInt4 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30024895453 : Int) * (-30024895453 : Int) * (1143801870614928252976329 : Int) = (901494346963580075209 : Int) * 1069486732323 * 1069486732323 := rfl
  have hBridge8 : (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) = N3.frac (901494346963580075209) (1143801870614928252976329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F01LogY ^ 2) = (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) := pow_two q11EdgeS003G004082F01LogY
  have hBridge10 : (q11EdgeS003G004082F01LogY ^ 2) = N3.frac (901494346963580075209) (1143801870614928252976329) := hBridge9.trans hBridge8
  have hInt11 : (1711603673415457538117944541238771020995857676402274364461473342672620780371429202543458396370081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1957735483403983075686135723382329659626925327095122422672791705410955298324277528352712514176359787456099247098016812649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (660468380497973525207548984561192362020122057941023097923119377400262062825736729761 : Int) * (901494346963580075209 : Int) * (1957735483403983075686135723382329659626925327095122422672791705410955298324277528352712514176359787456099247098016812649 : Int) = (595408511367113969185697644391537113257550489521782291995267353792541969930928218558004312429938088595049 : Int) * 1711603673415457538117944541238771020995857676402274364461473342672620780371429202543458396370081 * 1143801870614928252976329 := rfl
  have hBridge15 : (q11EdgeS003G004082F01LogP4 * (q11EdgeS003G004082F01LogY ^ 2)) = N3.frac (595408511367113969185697644391537113257550489521782291995267353792541969930928218558004312429938088595049) (1957735483403983075686135723382329659626925327095122422672791705410955298324277528352712514176359787456099247098016812649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1957735483403983075686135723382329659626925327095122422672791705410955298324277528352712514176359787456099247098016812649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1957735483403983075686135723382329659626925327095122422672791705410955298324277528352712514176359787456099247098016812649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (595408511367113969185697644391537113257550489521782291995267353792541969930928218558004312429938088595049 : Int) * 1957735483403983075686135723382329659626925327095122422672791705410955298324277528352712514176359787456099247098016812649 = (595408511367113969185697644391537113257550489521782291995267353792541969930928218558004312429938088595049 : Int) * 1957735483403983075686135723382329659626925327095122422672791705410955298324277528352712514176359787456099247098016812649 := rfl
  have hBridge19 : (q11EdgeS003G004082F01LogP4 * (q11EdgeS003G004082F01LogY ^ 2)) = q11EdgeS003G004082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F01LogY ^ 2) 4 q11EdgeS003G004082F01LogP4 q11EdgeS003G004082F01LogP5 q11EdgeS003G004082F01LogP4_exact hBridge19
theorem q11EdgeS003G004082F01LogP6_exact : (q11EdgeS003G004082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G004082F01LogP6 := by
  have hBridge1 : q11EdgeS003G004082F01LogP6 = N3.frac (536757407131453751721727060321718362520774876749244231757168325566882358299913802331225990072508892898669834044585020565040241) (2239261508086696668017533822824097922953561401438049392711097797547178539883878239529669678417779335465158461813065515283091326718820716224785521) := rfl
  have hBridge2 : q11EdgeS003G004082F01LogP5 = N3.frac (595408511367113969185697644391537113257550489521782291995267353792541969930928218558004312429938088595049) (1957735483403983075686135723382329659626925327095122422672791705410955298324277528352712514176359787456099247098016812649) := rfl
  have hBridge3 : q11EdgeS003G004082F01LogY = N3.frac (-30024895453) (1069486732323) := rfl
  have hInt4 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30024895453 : Int) * (-30024895453 : Int) * (1143801870614928252976329 : Int) = (901494346963580075209 : Int) * 1069486732323 * 1069486732323 := rfl
  have hBridge8 : (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) = N3.frac (901494346963580075209) (1143801870614928252976329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F01LogY ^ 2) = (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) := pow_two q11EdgeS003G004082F01LogY
  have hBridge10 : (q11EdgeS003G004082F01LogY ^ 2) = N3.frac (901494346963580075209) (1143801870614928252976329) := hBridge9.trans hBridge8
  have hInt11 : (1957735483403983075686135723382329659626925327095122422672791705410955298324277528352712514176359787456099247098016812649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2239261508086696668017533822824097922953561401438049392711097797547178539883878239529669678417779335465158461813065515283091326718820716224785521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (595408511367113969185697644391537113257550489521782291995267353792541969930928218558004312429938088595049 : Int) * (901494346963580075209 : Int) * (2239261508086696668017533822824097922953561401438049392711097797547178539883878239529669678417779335465158461813065515283091326718820716224785521 : Int) = (536757407131453751721727060321718362520774876749244231757168325566882358299913802331225990072508892898669834044585020565040241 : Int) * 1957735483403983075686135723382329659626925327095122422672791705410955298324277528352712514176359787456099247098016812649 * 1143801870614928252976329 := rfl
  have hBridge15 : (q11EdgeS003G004082F01LogP5 * (q11EdgeS003G004082F01LogY ^ 2)) = N3.frac (536757407131453751721727060321718362520774876749244231757168325566882358299913802331225990072508892898669834044585020565040241) (2239261508086696668017533822824097922953561401438049392711097797547178539883878239529669678417779335465158461813065515283091326718820716224785521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2239261508086696668017533822824097922953561401438049392711097797547178539883878239529669678417779335465158461813065515283091326718820716224785521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2239261508086696668017533822824097922953561401438049392711097797547178539883878239529669678417779335465158461813065515283091326718820716224785521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (536757407131453751721727060321718362520774876749244231757168325566882358299913802331225990072508892898669834044585020565040241 : Int) * 2239261508086696668017533822824097922953561401438049392711097797547178539883878239529669678417779335465158461813065515283091326718820716224785521 = (536757407131453751721727060321718362520774876749244231757168325566882358299913802331225990072508892898669834044585020565040241 : Int) * 2239261508086696668017533822824097922953561401438049392711097797547178539883878239529669678417779335465158461813065515283091326718820716224785521 := rfl
  have hBridge19 : (q11EdgeS003G004082F01LogP5 * (q11EdgeS003G004082F01LogY ^ 2)) = q11EdgeS003G004082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F01LogY ^ 2) 5 q11EdgeS003G004082F01LogP5 q11EdgeS003G004082F01LogP6 q11EdgeS003G004082F01LogP5_exact hBridge19
def q11EdgeS003G004082F01LogPositive : QI := ⟨((2986741676613 : Rat) / 1099511627776), ((2986741676615 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G004082F01LogPositive_exact : logPos q11EdgeS003G004082F01LogArgument q11EdgeS003G004082F01LogK = q11EdgeS003G004082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G004082F01LogArgument q11EdgeS003G004082F01LogK q11EdgeS003G004082F01LogDown q11EdgeS003G004082F01LogUp q11EdgeS003G004082F01LogY q11EdgeS003G004082F01LogH0 q11EdgeS003G004082F01LogP6 q11EdgeS003G004082F01LogPositive
    q11EdgeS003G004082F01LogDown_exact q11EdgeS003G004082F01LogUp_exact q11EdgeS003G004082F01LogY_exact q11EdgeS003G004082F01LogH0_exact q11EdgeS003G004082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F01LogDown = N3.frac (519730918435) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G004082F01LogUp = N3.frac (1039461836871) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G004082F01LogY = N3.frac (-30024895453) (1069486732323) := rfl
  have hBridge7 : q11EdgeS003G004082F01LogH0 = N3.frac (107703753324459572771952253525157167028637405734075118193072495830615423099390085989734535361340734033573368213356634347444) (107675451587219069162737464786028131279480892990231733247003543797602541407835264059399188279699788310085458590390924695695) := rfl
  have hBridge8 : q11EdgeS003G004082F01LogP6 = N3.frac (536757407131453751721727060321718362520774876749244231757168325566882358299913802331225990072508892898669834044585020565040241) (2239261508086696668017533822824097922953561401438049392711097797547178539883878239529669678417779335465158461813065515283091326718820716224785521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (519730918435 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 519730918434 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G004082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1069486732323 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1069486732322 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-30024895453 : Int) * 1 < (0 : Int) * 1069486732323 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30024895452 rfl
  have hBridge16 : q11EdgeS003G004082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G004082F01LogY) = N3.frac (30024895453) (1069486732323) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-30024895453) (1069486732323))
  have hInt18 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (107675451587219069162737464786028131279480892990231733247003543797602541407835264059399188279699788310085458590390924695695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (115157466869418306109609826727538506508046085303836972748878418687298956091786036627974682047894766355188131372716119779953208695449485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-30024895453 : Int) * (107703753324459572771952253525157167028637405734075118193072495830615423099390085989734535361340734033573368213356634347444 : Int) * (115157466869418306109609826727538506508046085303836972748878418687298956091786036627974682047894766355188131372716119779953208695449485 : Int) = (-3233793933462599860202911822800594645428496764210748143395619956164006475208548559906459455447787117268319372611106344485954977772132 : Int) * 1069486732323 * 107675451587219069162737464786028131279480892990231733247003543797602541407835264059399188279699788310085458590390924695695 := rfl
  have hBridge22 : (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogH0) = N3.frac (-3233793933462599860202911822800594645428496764210748143395619956164006475208548559906459455447787117268319372611106344485954977772132) (115157466869418306109609826727538506508046085303836972748878418687298956091786036627974682047894766355188131372716119779953208695449485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (115157466869418306109609826727538506508046085303836972748878418687298956091786036627974682047894766355188131372716119779953208695449485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (115157466869418306109609826727538506508046085303836972748878418687298956091786036627974682047894766355188131372716119779953208695449485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3233793933462599860202911822800594645428496764210748143395619956164006475208548559906459455447787117268319372611106344485954977772132 : Int) * (115157466869418306109609826727538506508046085303836972748878418687298956091786036627974682047894766355188131372716119779953208695449485 : Int) = (-6467587866925199720405823645601189290856993528421496286791239912328012950417097119812918910895574234536638745222212688971909955544264 : Int) * 1 * 115157466869418306109609826727538506508046085303836972748878418687298956091786036627974682047894766355188131372716119779953208695449485 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogH0)) = N3.frac (-6467587866925199720405823645601189290856993528421496286791239912328012950417097119812918910895574234536638745222212688971909955544264) (115157466869418306109609826727538506508046085303836972748878418687298956091786036627974682047894766355188131372716119779953208695449485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2239261508086696668017533822824097922953561401438049392711097797547178539883878239529669678417779335465158461813065515283091326718820716224785521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2394860473100314259265364190641274923239775800099319878129666557476814181048679266262992312778605058312706748541848416007629559306494349219324335595813095283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30024895453 : Int) * (536757407131453751721727060321718362520774876749244231757168325566882358299913802331225990072508892898669834044585020565040241 : Int) * (2394860473100314259265364190641274923239775800099319878129666557476814181048679266262992312778605058312706748541848416007629559306494349219324335595813095283 : Int) = (16116085032745255523349473734760618379996619214945018555272281458468709767104998733906768029243495398695335889953525383235188222762924173 : Int) * 1069486732323 * 2239261508086696668017533822824097922953561401438049392711097797547178539883878239529669678417779335465158461813065515283091326718820716224785521 := rfl
  have hBridge32 : ((-q11EdgeS003G004082F01LogY) * q11EdgeS003G004082F01LogP6) = N3.frac (16116085032745255523349473734760618379996619214945018555272281458468709767104998733906768029243495398695335889953525383235188222762924173) (2394860473100314259265364190641274923239775800099319878129666557476814181048679266262992312778605058312706748541848416007629559306494349219324335595813095283) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1069486732323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-30024895453 : Int) * (-30024895453 : Int) * (1143801870614928252976329 : Int) = (901494346963580075209 : Int) * 1069486732323 * 1069486732323 := rfl
  have hBridge37 : (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) = N3.frac (901494346963580075209) (1143801870614928252976329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G004082F01LogY ^ 2) = (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogY) := pow_two q11EdgeS003G004082F01LogY
  have hBridge39 : (q11EdgeS003G004082F01LogY ^ 2) = N3.frac (901494346963580075209) (1143801870614928252976329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1143801870614928252976329 - (901494346963580075209 : Int) * 1) * (1143801870614928252976329 : Int) = (1142900376267964672901120 : Int) * 1 * 1143801870614928252976329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G004082F01LogY ^ 2)) = N3.frac (1142900376267964672901120) (1143801870614928252976329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2394860473100314259265364190641274923239775800099319878129666557476814181048679266262992312778605058312706748541848416007629559306494349219324335595813095283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1143801870614928252976329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2392972949365888325377116508236836834746138440792750618022765116893074910119996504658885795338996972749920358918149171224354058344827445364390264731588362240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1142900376267964672901120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (16116085032745255523349473734760618379996619214945018555272281458468709767104998733906768029243495398695335889953525383235188222762924173 : Int) * 1143801870614928252976329 * (2392972949365888325377116508236836834746138440792750618022765116893074910119996504658885795338996972749920358918149171224354058344827445364390264731588362240 : Int) = (16116085032745255523349473734760618379996619214945018555272281458468709767104998733906768029243495398695335889953525383235188222762924173 : Int) * 2394860473100314259265364190641274923239775800099319878129666557476814181048679266262992312778605058312706748541848416007629559306494349219324335595813095283 * (1142900376267964672901120 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G004082F01LogY) * q11EdgeS003G004082F01LogP6) / ((1 : Rat) - (q11EdgeS003G004082F01LogY ^ 2))) = N3.frac (16116085032745255523349473734760618379996619214945018555272281458468709767104998733906768029243495398695335889953525383235188222762924173) (2392972949365888325377116508236836834746138440792750618022765116893074910119996504658885795338996972749920358918149171224354058344827445364390264731588362240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2392972949365888325377116508236836834746138440792750618022765116893074910119996504658885795338996972749920358918149171224354058344827445364390264731588362240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1196486474682944162688558254118418417373069220396375309011382558446537455059998252329442897669498486374960179459074585612177029172413722682195132365794181120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (16116085032745255523349473734760618379996619214945018555272281458468709767104998733906768029243495398695335889953525383235188222762924173 : Int) * (1196486474682944162688558254118418417373069220396375309011382558446537455059998252329442897669498486374960179459074585612177029172413722682195132365794181120 : Int) = (16116085032745255523349473734760618379996619214945018555272281458468709767104998733906768029243495398695335889953525383235188222762924173 : Int) * 1 * 2392972949365888325377116508236836834746138440792750618022765116893074910119996504658885795338996972749920358918149171224354058344827445364390264731588362240 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G004082F01LogY) * q11EdgeS003G004082F01LogP6) / ((1 : Rat) - (q11EdgeS003G004082F01LogY ^ 2)))) = N3.frac (16116085032745255523349473734760618379996619214945018555272281458468709767104998733906768029243495398695335889953525383235188222762924173) (1196486474682944162688558254118418417373069220396375309011382558446537455059998252329442897669498486374960179459074585612177029172413722682195132365794181120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G004082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G004082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G004082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G004082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1039461836871 : Int) * 549755813888 - (519730918435 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G004082F01LogUp - q11EdgeS003G004082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1039461836870 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (519730918435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1039461836870 : Int) = (1 : Int) * 1099511627776 * (519730918435 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G004082F01LogUp - q11EdgeS003G004082F01LogDown) / q11EdgeS003G004082F01LogDown) = N3.frac (1) (1039461836870) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (115157466869418306109609826727538506508046085303836972748878418687298956091786036627974682047894766355188131372716119779953208695449485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1196486474682944162688558254118418417373069220396375309011382558446537455059998252329442897669498486374960179459074585612177029172413722682195132365794181120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13161351221512385789574140795302602591103761424360128399125208142911912005659980775623871874364483350124561974049820441733947320896550949504146456023735992320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-6467587866925199720405823645601189290856993528421496286791239912328012950417097119812918910895574234536638745222212688971909955544264 : Int) * 1196486474682944162688558254118418417373069220396375309011382558446537455059998252329442897669498486374960179459074585612177029172413722682195132365794181120 - (16116085032745255523349473734760618379996619214945018555272281458468709767104998733906768029243495398695335889953525383235188222762924173 : Int) * 115157466869418306109609826727538506508046085303836972748878418687298956091786036627974682047894766355188131372716119779953208695449485) * (13161351221512385789574140795302602591103761424360128399125208142911912005659980775623871874364483350124561974049820441733947320896550949504146456023735992320 : Int) = (-739180860665493379331954364100594230627153611134471337798258298152025634697812747196154887008428022404412835590290090720607158593380656913645548788537683471 : Int) * 115157466869418306109609826727538506508046085303836972748878418687298956091786036627974682047894766355188131372716119779953208695449485 * 1196486474682944162688558254118418417373069220396375309011382558446537455059998252329442897669498486374960179459074585612177029172413722682195132365794181120 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082F01LogY) * q11EdgeS003G004082F01LogP6) / ((1 : Rat) - (q11EdgeS003G004082F01LogY ^ 2))))) = N3.frac (-739180860665493379331954364100594230627153611134471337798258298152025634697812747196154887008428022404412835590290090720607158593380656913645548788537683471) (13161351221512385789574140795302602591103761424360128399125208142911912005659980775623871874364483350124561974049820441733947320896550949504146456023735992320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G004082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13161351221512385789574140795302602591103761424360128399125208142911912005659980775623871874364483350124561974049820441733947320896550949504146456023735992320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1255164262915838793713964538126240023718238966403973426735421003619376373830793454706561267315338454258400151638967556165117961969046683264174123384832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-739180860665493379331954364100594230627153611134471337798258298152025634697812747196154887008428022404412835590290090720607158593380656913645548788537683471 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 13161351221512385789574140795302602591103761424360128399125208142911912005659980775623871874364483350124561974049820441733947320896550949504146456023735992320) * (1255164262915838793713964538126240023718238966403973426735421003619376373830793454706561267315338454258400151638967556165117961969046683264174123384832000000000000000000000 : Int) = (3409560499719287522261796672745809095502897332735202824462077581146406529298494358086859054315921595992002087353186148096087317626823787971079840992323541761800571943642401 : Int) * 13161351221512385789574140795302602591103761424360128399125208142911912005659980775623871874364483350124561974049820441733947320896550949504146456023735992320 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082F01LogY) * q11EdgeS003G004082F01LogP6) / ((1 : Rat) - (q11EdgeS003G004082F01LogY ^ 2))))) + ((q11EdgeS003G004082F01LogK : Rat) * L2.lo)) = N3.frac (3409560499719287522261796672745809095502897332735202824462077581146406529298494358086859054315921595992002087353186148096087317626823787971079840992323541761800571943642401) (1255164262915838793713964538126240023718238966403973426735421003619376373830793454706561267315338454258400151638967556165117961969046683264174123384832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (115157466869418306109609826727538506508046085303836972748878418687298956091786036627974682047894766355188131372716119779953208695449485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1196486474682944162688558254118418417373069220396375309011382558446537455059998252329442897669498486374960179459074585612177029172413722682195132365794181120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (877423414767492385971609386353506839406917428290675226608347209527460800377332051708258124957632223341637464936654696115596488059770063300276430401582399488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-6467587866925199720405823645601189290856993528421496286791239912328012950417097119812918910895574234536638745222212688971909955544264 : Int) * 1196486474682944162688558254118418417373069220396375309011382558446537455059998252329442897669498486374960179459074585612177029172413722682195132365794181120 + (16116085032745255523349473734760618379996619214945018555272281458468709767104998733906768029243495398695335889953525383235188222762924173 : Int) * 115157466869418306109609826727538506508046085303836972748878418687298956091786036627974682047894766355188131372716119779953208695449485) * (877423414767492385971609386353506839406917428290675226608347209527460800377332051708258124957632223341637464936654696115596488059770063300276430401582399488 : Int) = (-49278724044366225265160032892013240607564345931315848895888845028215681765454837007322884808807870017230929263128879463287317934293539898831427192516890111 : Int) * 115157466869418306109609826727538506508046085303836972748878418687298956091786036627974682047894766355188131372716119779953208695449485 * 1196486474682944162688558254118418417373069220396375309011382558446537455059998252329442897669498486374960179459074585612177029172413722682195132365794181120 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082F01LogY) * q11EdgeS003G004082F01LogP6) / ((1 : Rat) - (q11EdgeS003G004082F01LogY ^ 2))))) = N3.frac (-49278724044366225265160032892013240607564345931315848895888845028215681765454837007322884808807870017230929263128879463287317934293539898831427192516890111) (877423414767492385971609386353506839406917428290675226608347209527460800377332051708258124957632223341637464936654696115596488059770063300276430401582399488) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (877423414767492385971609386353506839406917428290675226608347209527460800377332051708258124957632223341637464936654696115596488059770063300276430401582399488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1039461836870 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4387117073837461929858046931767534197034587141453376133041736047637304001886660258541290624788161116708187324683273480577982440298850316501382152007911997440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-49278724044366225265160032892013240607564345931315848895888845028215681765454837007322884808807870017230929263128879463287317934293539898831427192516890111 : Int) * 1039461836870 + (1 : Int) * 877423414767492385971609386353506839406917428290675226608347209527460800377332051708258124957632223341637464936654696115596488059770063300276430401582399488) * (4387117073837461929858046931767534197034587141453376133041736047637304001886660258541290624788161116708187324683273480577982440298850316501382152007911997440 : Int) = (-246393620217610560530861667373905211489107023838699853782989347092890026713634553958306916830841616726268085657339593952825561864347334713295539272706754043 : Int) * 877423414767492385971609386353506839406917428290675226608347209527460800377332051708258124957632223341637464936654696115596488059770063300276430401582399488 * 1039461836870 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082F01LogY) * q11EdgeS003G004082F01LogP6) / ((1 : Rat) - (q11EdgeS003G004082F01LogY ^ 2))))) + ((q11EdgeS003G004082F01LogUp - q11EdgeS003G004082F01LogDown) / q11EdgeS003G004082F01LogDown)) = N3.frac (-246393620217610560530861667373905211489107023838699853782989347092890026713634553958306916830841616726268085657339593952825561864347334713295539272706754043) (4387117073837461929858046931767534197034587141453376133041736047637304001886660258541290624788161116708187324683273480577982440298850316501382152007911997440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G004082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4387117073837461929858046931767534197034587141453376133041736047637304001886660258541290624788161116708187324683273480577982440298850316501382152007911997440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (418388087638612931237988179375413341239412988801324475578473667873125457943597818235520422438446151419466717212989185388372653989682227754724707794944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-246393620217610560530861667373905211489107023838699853782989347092890026713634553958306916830841616726268085657339593952825561864347334713295539272706754043 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 4387117073837461929858046931767534197034587141453376133041736047637304001886660258541290624788161116708187324683273480577982440298850316501382152007911997440) * (418388087638612931237988179375413341239412988801324475578473667873125457943597818235520422438446151419466717212989185388372653989682227754724707794944000000000000000000000 : Int) = (1136520166573498345286810297841263558724040662082070113990948356623730335134200735669000783981395121565411881561288020659213297290013050635538891911114696706270680462133493 : Int) * 4387117073837461929858046931767534197034587141453376133041736047637304001886660258541290624788161116708187324683273480577982440298850316501382152007911997440 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082F01LogY) * q11EdgeS003G004082F01LogP6) / ((1 : Rat) - (q11EdgeS003G004082F01LogY ^ 2))))) + ((q11EdgeS003G004082F01LogUp - q11EdgeS003G004082F01LogDown) / q11EdgeS003G004082F01LogDown)) + ((q11EdgeS003G004082F01LogK : Rat) * L2.hi)) = N3.frac (1136520166573498345286810297841263558724040662082070113990948356623730335134200735669000783981395121565411881561288020659213297290013050635538891911114696706270680462133493) (418388087638612931237988179375413341239412988801324475578473667873125457943597818235520422438446151419466717212989185388372653989682227754724707794944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1255164262915838793713964538126240023718238966403973426735421003619376373830793454706561267315338454258400151638967556165117961969046683264174123384832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2986741676613 : Int) * 1255164262915838793713964538126240023718238966403973426735421003619376373830793454706561267315338454258400151638967556165117961969046683264174123384832000000000000000000000 ≤ (3409560499719287522261796672745809095502897332735202824462077581146406529298494358086859054315921595992002087353186148096087317626823787971079840992323541761800571943642401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1133115814560007114693044188658950814699775868961465324530839133157866567653352532762899919472174097668046548148703462146498851094095506746250229628845714442052457962930176 rfl
  have hInt115 : (3409560499719287522261796672745809095502897332735202824462077581146406529298494358086859054315921595992002087353186148096087317626823787971079840992323541761800571943642401 : Int) * 1099511627776 < ((2986741676613 : Int)+1) * 1255164262915838793713964538126240023718238966403973426735421003619376373830793454706561267315338454258400151638967556165117961969046683264174123384832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122048448355831679020920349467289209018463097442508102204581870461509806177440921943661347843164356590353603490264094018619110874951176517923893755986285557947542037069823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082F01LogY) * q11EdgeS003G004082F01LogP6) / ((1 : Rat) - (q11EdgeS003G004082F01LogY ^ 2))))) + ((q11EdgeS003G004082F01LogK : Rat) * L2.lo))) = N3.frac (2986741676613) 1099511627776 := root129_rdn_cert (2986741676613 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (418388087638612931237988179375413341239412988801324475578473667873125457943597818235520422438446151419466717212989185388372653989682227754724707794944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2986741676615 : Int)-1) * 418388087638612931237988179375413341239412988801324475578473667873125457943597818235520422438446151419466717212989185388372653989682227754724707794944000000000000000000000 < (1136520166573498345286810297841263558724040662082070113990948356623730335134200735669000783981395121565411881561288020659213297290013050635538891911114696706270680462133493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401875598013378646331656170632455000233002004864759010880974641847162000089066696161691708277680188848778996662517756754065671339799840662762209908605621383556818238701567 rfl
  have hInt119 : (1136520166573498345286810297841263558724040662082070113990948356623730335134200735669000783981395121565411881561288020659213297290013050635538891911114696706270680462133493 : Int) * 1099511627776 ≤ (2986741676615 : Int) * 418388087638612931237988179375413341239412988801324475578473667873125457943597818235520422438446151419466717212989185388372653989682227754724707794944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16512489625234284906332008742958341006410983936565464697499026025963457854531122073828714160765962570687720550471428634306982649882387091962497886338378616443181761298432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082F01LogY) * q11EdgeS003G004082F01LogP6) / ((1 : Rat) - (q11EdgeS003G004082F01LogY ^ 2))))) + ((q11EdgeS003G004082F01LogUp - q11EdgeS003G004082F01LogDown) / q11EdgeS003G004082F01LogDown)) + ((q11EdgeS003G004082F01LogK : Rat) * L2.hi))) = N3.frac (2986741676615) 1099511627776 := root129_rup_cert (2986741676615 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G004082F01LogPositive.lo = N3.frac (2986741676613) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G004082F01LogPositive.hi = N3.frac (2986741676615) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2986741676613 : Int) * 1099511627776 = (2986741676613 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082F01LogY) * q11EdgeS003G004082F01LogP6) / ((1 : Rat) - (q11EdgeS003G004082F01LogY ^ 2))))) + ((q11EdgeS003G004082F01LogK : Rat) * L2.lo))) = q11EdgeS003G004082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2986741676615 : Int) * 1099511627776 = (2986741676615 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G004082F01LogY * q11EdgeS003G004082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082F01LogY) * q11EdgeS003G004082F01LogP6) / ((1 : Rat) - (q11EdgeS003G004082F01LogY ^ 2))))) + ((q11EdgeS003G004082F01LogUp - q11EdgeS003G004082F01LogDown) / q11EdgeS003G004082F01LogDown)) + ((q11EdgeS003G004082F01LogK : Rat) * L2.hi))) = q11EdgeS003G004082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G004082F01LogValue : QI := ⟨((2986741676613 : Rat) / 1099511627776), ((2986741676615 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G004082F01LogValue_exact : logI q11EdgeS003G004082F01LogArgument = q11EdgeS003G004082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G004082F01LogArgument q11EdgeS003G004082F01LogK q11EdgeS003G004082F01LogPositive q11EdgeS003G004082F01LogValue q11EdgeS003G004082F01LogK_exact q11EdgeS003G004082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F01LogArgument = N3.frac (24070268627739860679477563019398124089835481) (1591300619533030512853638941169162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1591300619533030512853638941169162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1591300619533030512853638941169162024999999 rfl
  have hInt7 : (0 : Int) * 1591300619533030512853638941169162025000000 < (24070268627739860679477563019398124089835481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24070268627739860679477563019398124089835480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G004082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082F01LogPositive.lo = N3.frac (2986741676613) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G004082F01LogPositive.hi = N3.frac (2986741676615) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G004082F01LogValue.lo = N3.frac (2986741676613) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G004082F01LogValue.hi = N3.frac (2986741676615) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2986741676613 : Int) * 1099511627776 = (2986741676613 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G004082F01LogPositive.lo = q11EdgeS003G004082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2986741676615 : Int) * 1099511627776 = (2986741676615 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G004082F01LogPositive.hi = q11EdgeS003G004082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G004082F01AtanMagnitude : Rat := ((4898479027301885475941 : Rat) / 274174847175000000000)
def q11EdgeS003G004082F01AtanReduced : Rat := ((274174847175000000000 : Rat) / 4898479027301885475941)
def q11EdgeS003G004082F01AtanRatio : Rat := ((274174847175000000000 : Rat) / 4898479027301885475941)
def q11EdgeS003G004082F01AtanDown : Rat := ((61541231641 : Rat) / 1099511627776)
def q11EdgeS003G004082F01AtanUp : Rat := ((30770615821 : Rat) / 549755813888)
def q11EdgeS003G004082F01AtanIndex : Nat := 0
theorem q11EdgeS003G004082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G004082F01AtanArgument = q11EdgeS003G004082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G004082F01AtanArgument = N3.frac (4898479027301885475941) (274174847175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt5 : (0 : Int) * 274174847175000000000 ≤ (4898479027301885475941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4898479027301885475941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G004082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G004082F01AtanMagnitude = N3.frac (4898479027301885475941) (274174847175000000000) := rfl
  have hInt8 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4898479027301885475941 : Int) * 274174847175000000000 = (4898479027301885475941 : Int) * 274174847175000000000 := rfl
  have hBridge11 : q11EdgeS003G004082F01AtanArgument = q11EdgeS003G004082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G004082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G004082F01AtanMagnitude = q11EdgeS003G004082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G004082F01AtanMagnitude = N3.frac (4898479027301885475941) (274174847175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt5 : (1 : Int) * 274174847175000000000 < (4898479027301885475941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4624304180126885475940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G004082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4898479027301885475941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4898479027301885475941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 274174847175000000000 * (4898479027301885475941 : Int) = (274174847175000000000 : Int) * 1 * (4898479027301885475941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G004082F01AtanMagnitude) = N3.frac (274174847175000000000) (4898479027301885475941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G004082F01AtanReduced = N3.frac (274174847175000000000) (4898479027301885475941) := rfl
  have hInt14 : (4898479027301885475941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4898479027301885475941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (274174847175000000000 : Int) * 4898479027301885475941 = (274174847175000000000 : Int) * 4898479027301885475941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G004082F01AtanMagnitude) = q11EdgeS003G004082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G004082F01AtanIndex_exact : atIdx q11EdgeS003G004082F01AtanReduced = q11EdgeS003G004082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G004082F01AtanReduced = N3.frac (274174847175000000000) (4898479027301885475941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4898479027301885475941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4898479027301885475940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (274174847175000000000 : Int) * 8 < (1 : Int) * 4898479027301885475941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2705080249901885475940 rfl
  have hBridge13 : q11EdgeS003G004082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G004082F01AtanIndex]
theorem q11EdgeS003G004082F01AtanRatio_exact : (q11EdgeS003G004082F01AtanReduced - (q11EdgeS003G004082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G004082F01AtanReduced * ((q11EdgeS003G004082F01AtanIndex : Rat) / 4)) = q11EdgeS003G004082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G004082F01AtanReduced = N3.frac (274174847175000000000) (4898479027301885475941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G004082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G004082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G004082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G004082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4898479027301885475941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4898479027301885475941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((274174847175000000000 : Int) * 1 - (0 : Int) * 4898479027301885475941) * (4898479027301885475941 : Int) = (274174847175000000000 : Int) * 4898479027301885475941 * 1 := rfl
  have hBridge16 : (q11EdgeS003G004082F01AtanReduced - ((q11EdgeS003G004082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (274174847175000000000) (4898479027301885475941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4898479027301885475941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (274174847175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4898479027301885475941 * 1 := rfl
  have hBridge22 : (q11EdgeS003G004082F01AtanReduced * ((q11EdgeS003G004082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G004082F01AtanReduced * ((q11EdgeS003G004082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4898479027301885475941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4898479027301885475941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274174847175000000000 : Int) * 1 * (4898479027301885475941 : Int) = (274174847175000000000 : Int) * 4898479027301885475941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082F01AtanReduced - ((q11EdgeS003G004082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082F01AtanReduced * ((q11EdgeS003G004082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (274174847175000000000) (4898479027301885475941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G004082F01AtanRatio = N3.frac (274174847175000000000) (4898479027301885475941) := rfl
  have hInt35 : (4898479027301885475941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4898479027301885475941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (274174847175000000000 : Int) * 4898479027301885475941 = (274174847175000000000 : Int) * 4898479027301885475941 := rfl
  have hBridge38 : ((q11EdgeS003G004082F01AtanReduced - ((q11EdgeS003G004082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082F01AtanReduced * ((q11EdgeS003G004082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G004082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G004082F01AtanDown_exact : rdn q11EdgeS003G004082F01AtanRatio = q11EdgeS003G004082F01AtanDown := by
  have hBridge1 : q11EdgeS003G004082F01AtanRatio = N3.frac (274174847175000000000) (4898479027301885475941) := rfl
  have hInt2 : 0 < (4898479027301885475941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (61541231641 : Int) * 4898479027301885475941 ≤ (274174847175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4854587821861386550819 rfl
  have hInt4 : (274174847175000000000 : Int) * 1099511627776 < ((61541231641 : Int)+1) * 4898479027301885475941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43891205440498925121 rfl
  have hBridge5 : (rdn q11EdgeS003G004082F01AtanRatio) = N3.frac (61541231641) 1099511627776 := root129_rdn_cert (61541231641 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082F01AtanDown = N3.frac (61541231641) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61541231641 : Int) * 1099511627776 = (61541231641 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G004082F01AtanRatio) = q11EdgeS003G004082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G004082F01AtanUp_exact : rup q11EdgeS003G004082F01AtanRatio = q11EdgeS003G004082F01AtanUp := by
  have hBridge1 : q11EdgeS003G004082F01AtanRatio = N3.frac (274174847175000000000) (4898479027301885475941) := rfl
  have hInt2 : 0 < (4898479027301885475941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((61541231642 : Int)-1) * 4898479027301885475941 < (274174847175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4854587821861386550818 rfl
  have hInt4 : (274174847175000000000 : Int) * 1099511627776 ≤ (61541231642 : Int) * 4898479027301885475941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43891205440498925122 rfl
  have hBridge5 : (rup q11EdgeS003G004082F01AtanRatio) = N3.frac (61541231642) 1099511627776 := root129_rup_cert (61541231642 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082F01AtanUp = N3.frac (30770615821) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61541231642 : Int) * 549755813888 = (30770615821 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G004082F01AtanRatio) = q11EdgeS003G004082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G004082F01AtanH0 : Rat := ((8938169778703419302820596479966682278296300298807019328332028262872873259687219418824862738698868200944714161895550456580533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G004082F01AtanH1 : Rat := ((2462438084947788488880281849298406713677604254748878803859611925038622658228858713931607343094669947 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G004082F01AtanH2 : Rat := ((1221691761286463894154655889339420295952761482311106162753298856541025105493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G004082F01AtanH3 : Rat := ((144337014111097359510659453166561689488625576399455 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G004082F01AtanH4 : Rat := ((13264098107033899945792007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G004082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082F01AtanP1 : Rat := ((3787323191891219552881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G004082F01AtanP2 : Rat := ((14343816959837095443591996617979409555400161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G004082F01AtanP3 : Rat := ((54324670632233637293149322069102766952119702590061861485455413841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G004082F01AtanP4 : Rat := ((205745084977310295321893746712969879778825369975272118606000627863719815039036838825921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G004082F01AtanP5 : Rat := ((779223131952197032916608828390687057086550154146608260732950189239172323591884433749290246293235974613028401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G004082F01AtanP6 : Rat := ((2951169839300667817419432489180943259124557670785143230763398751806436923782679831132659122542740712839961846758195029536574373281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G004082F01AtanH6_exact : hsum (-q11EdgeS003G004082F01AtanDown ^ 2) 6 0 = q11EdgeS003G004082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G004082F01AtanDown = N3.frac (61541231641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61541231641 : Int) * (61541231641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3787323191891219552881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F01AtanDown ^ 2) = (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) := pow_two q11EdgeS003G004082F01AtanDown
  have hBridge8 : (q11EdgeS003G004082F01AtanDown ^ 2) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F01AtanDown ^ 2)) = N3.frac (-3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G004082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G004082F01AtanH5_exact : hsum (-q11EdgeS003G004082F01AtanDown ^ 2) 5 1 = q11EdgeS003G004082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G004082F01AtanDown = N3.frac (61541231641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61541231641 : Int) * (61541231641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3787323191891219552881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F01AtanDown ^ 2) = (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) := pow_two q11EdgeS003G004082F01AtanDown
  have hBridge8 : (q11EdgeS003G004082F01AtanDown ^ 2) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F01AtanDown ^ 2)) = N3.frac (-3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3787323191891219552881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F01AtanDown ^ 2)) * q11EdgeS003G004082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082F01AtanDown ^ 2)) * q11EdgeS003G004082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082F01AtanDown ^ 2)) * q11EdgeS003G004082F01AtanH6)) = q11EdgeS003G004082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F01AtanDown ^ 2) 5 0 q11EdgeS003G004082F01AtanH6 q11EdgeS003G004082F01AtanH5 q11EdgeS003G004082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0f57d7f2a0a15f48 : q11EdgeS003G004082F01AtanH4 = N3.frac (13264098107033899945792007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G004082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F01AtanH4_exact : hsum (-q11EdgeS003G004082F01AtanDown ^ 2) 4 2 = q11EdgeS003G004082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G004082F01AtanDown = N3.frac (61541231641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61541231641 : Int) * (61541231641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3787323191891219552881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F01AtanDown ^ 2) = (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) := pow_two q11EdgeS003G004082F01AtanDown
  have hBridge8 : (q11EdgeS003G004082F01AtanDown ^ 2) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F01AtanDown ^ 2)) = N3.frac (-3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F01AtanH4 = N3.frac (13264098107033899945792007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0f57d7f2a0a15f48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3787323191891219552881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3787323191891219552881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F01AtanDown ^ 2)) * q11EdgeS003G004082F01AtanH5) = N3.frac (-3787323191891219552881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3787323191891219552881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13264098107033899945792007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082F01AtanDown ^ 2)) * q11EdgeS003G004082F01AtanH5)) = N3.frac (13264098107033899945792007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13264098107033899945792007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13264098107033899945792007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082F01AtanDown ^ 2)) * q11EdgeS003G004082F01AtanH5)) = q11EdgeS003G004082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F01AtanDown ^ 2) 4 1 q11EdgeS003G004082F01AtanH5 q11EdgeS003G004082F01AtanH4 q11EdgeS003G004082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fcbf23845ea501d1 : q11EdgeS003G004082F01AtanH3 = N3.frac (144337014111097359510659453166561689488625576399455) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G004082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F01AtanH3_exact : hsum (-q11EdgeS003G004082F01AtanDown ^ 2) 3 3 = q11EdgeS003G004082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G004082F01AtanDown = N3.frac (61541231641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61541231641 : Int) * (61541231641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3787323191891219552881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F01AtanDown ^ 2) = (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) := pow_two q11EdgeS003G004082F01AtanDown
  have hBridge8 : (q11EdgeS003G004082F01AtanDown ^ 2) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F01AtanDown ^ 2)) = N3.frac (-3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F01AtanH3 = N3.frac (144337014111097359510659453166561689488625576399455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fcbf23845ea501d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F01AtanH4 = N3.frac (13264098107033899945792007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0f57d7f2a0a15f48
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3787323191891219552881 : Int) * (13264098107033899945792007 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-50235426380289913072192181764332779615963622167 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F01AtanDown ^ 2)) * q11EdgeS003G004082F01AtanH4) = N3.frac (-50235426380289913072192181764332779615963622167) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-50235426380289913072192181764332779615963622167 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144337014111097359510659453166561689488625576399455 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082F01AtanDown ^ 2)) * q11EdgeS003G004082F01AtanH4)) = N3.frac (144337014111097359510659453166561689488625576399455) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144337014111097359510659453166561689488625576399455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144337014111097359510659453166561689488625576399455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082F01AtanDown ^ 2)) * q11EdgeS003G004082F01AtanH4)) = q11EdgeS003G004082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F01AtanDown ^ 2) 3 2 q11EdgeS003G004082F01AtanH4 q11EdgeS003G004082F01AtanH3 q11EdgeS003G004082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_402f5bac59901f2c : q11EdgeS003G004082F01AtanH2 = N3.frac (1221691761286463894154655889339420295952761482311106162753298856541025105493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G004082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F01AtanH2_exact : hsum (-q11EdgeS003G004082F01AtanDown ^ 2) 2 4 = q11EdgeS003G004082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G004082F01AtanDown = N3.frac (61541231641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61541231641 : Int) * (61541231641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3787323191891219552881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F01AtanDown ^ 2) = (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) := pow_two q11EdgeS003G004082F01AtanDown
  have hBridge8 : (q11EdgeS003G004082F01AtanDown ^ 2) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F01AtanDown ^ 2)) = N3.frac (-3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F01AtanH2 = N3.frac (1221691761286463894154655889339420295952761482311106162753298856541025105493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_402f5bac59901f2c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F01AtanH3 = N3.frac (144337014111097359510659453166561689488625576399455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fcbf23845ea501d1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3787323191891219552881 : Int) * (144337014111097359510659453166561689488625576399455 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-546650920991289249313855735084447103136971644739555044994848190952079855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F01AtanDown ^ 2)) * q11EdgeS003G004082F01AtanH3) = N3.frac (-546650920991289249313855735084447103136971644739555044994848190952079855) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-546650920991289249313855735084447103136971644739555044994848190952079855 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221691761286463894154655889339420295952761482311106162753298856541025105493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082F01AtanDown ^ 2)) * q11EdgeS003G004082F01AtanH3)) = N3.frac (1221691761286463894154655889339420295952761482311106162753298856541025105493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221691761286463894154655889339420295952761482311106162753298856541025105493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221691761286463894154655889339420295952761482311106162753298856541025105493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082F01AtanDown ^ 2)) * q11EdgeS003G004082F01AtanH3)) = q11EdgeS003G004082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F01AtanDown ^ 2) 2 3 q11EdgeS003G004082F01AtanH3 q11EdgeS003G004082F01AtanH2 q11EdgeS003G004082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f4faf0cebf95cc31 : q11EdgeS003G004082F01AtanH1 = N3.frac (2462438084947788488880281849298406713677604254748878803859611925038622658228858713931607343094669947) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G004082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F01AtanH1_exact : hsum (-q11EdgeS003G004082F01AtanDown ^ 2) 1 5 = q11EdgeS003G004082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G004082F01AtanDown = N3.frac (61541231641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61541231641 : Int) * (61541231641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3787323191891219552881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F01AtanDown ^ 2) = (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) := pow_two q11EdgeS003G004082F01AtanDown
  have hBridge8 : (q11EdgeS003G004082F01AtanDown ^ 2) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F01AtanDown ^ 2)) = N3.frac (-3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F01AtanH1 = N3.frac (2462438084947788488880281849298406713677604254748878803859611925038622658228858713931607343094669947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f4faf0cebf95cc31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F01AtanH2 = N3.frac (1221691761286463894154655889339420295952761482311106162753298856541025105493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_402f5bac59901f2c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3787323191891219552881 : Int) * (1221691761286463894154655889339420295952761482311106162753298856541025105493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4626941540862656285968221327425978688519468573055145429221131996041125047781121344913867317075333 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F01AtanDown ^ 2)) * q11EdgeS003G004082F01AtanH2) = N3.frac (-4626941540862656285968221327425978688519468573055145429221131996041125047781121344913867317075333) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4626941540862656285968221327425978688519468573055145429221131996041125047781121344913867317075333 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462438084947788488880281849298406713677604254748878803859611925038622658228858713931607343094669947 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082F01AtanDown ^ 2)) * q11EdgeS003G004082F01AtanH2)) = N3.frac (2462438084947788488880281849298406713677604254748878803859611925038622658228858713931607343094669947) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462438084947788488880281849298406713677604254748878803859611925038622658228858713931607343094669947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462438084947788488880281849298406713677604254748878803859611925038622658228858713931607343094669947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082F01AtanDown ^ 2)) * q11EdgeS003G004082F01AtanH2)) = q11EdgeS003G004082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F01AtanDown ^ 2) 1 4 q11EdgeS003G004082F01AtanH2 q11EdgeS003G004082F01AtanH1 q11EdgeS003G004082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7562253f488199bf : q11EdgeS003G004082F01AtanH0 = N3.frac (8938169778703419302820596479966682278296300298807019328332028262872873259687219418824862738698868200944714161895550456580533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G004082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F01AtanH0_exact : hsum (-q11EdgeS003G004082F01AtanDown ^ 2) 0 6 = q11EdgeS003G004082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G004082F01AtanDown = N3.frac (61541231641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61541231641 : Int) * (61541231641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3787323191891219552881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F01AtanDown ^ 2) = (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) := pow_two q11EdgeS003G004082F01AtanDown
  have hBridge8 : (q11EdgeS003G004082F01AtanDown ^ 2) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F01AtanDown ^ 2)) = N3.frac (-3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F01AtanH0 = N3.frac (8938169778703419302820596479966682278296300298807019328332028262872873259687219418824862738698868200944714161895550456580533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7562253f488199bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F01AtanH1 = N3.frac (2462438084947788488880281849298406713677604254748878803859611925038622658228858713931607343094669947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f4faf0cebf95cc31
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3787323191891219552881 : Int) * (2462438084947788488880281849298406713677604254748878803859611925038622658228858713931607343094669947 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-9326048867718960337163451023753866256130273346240143626206407540470750601135320566858410416809384980690328990019607967307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F01AtanDown ^ 2)) * q11EdgeS003G004082F01AtanH1) = N3.frac (-9326048867718960337163451023753866256130273346240143626206407540470750601135320566858410416809384980690328990019607967307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-9326048867718960337163451023753866256130273346240143626206407540470750601135320566858410416809384980690328990019607967307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8938169778703419302820596479966682278296300298807019328332028262872873259687219418824862738698868200944714161895550456580533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082F01AtanDown ^ 2)) * q11EdgeS003G004082F01AtanH1)) = N3.frac (8938169778703419302820596479966682278296300298807019328332028262872873259687219418824862738698868200944714161895550456580533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8938169778703419302820596479966682278296300298807019328332028262872873259687219418824862738698868200944714161895550456580533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8938169778703419302820596479966682278296300298807019328332028262872873259687219418824862738698868200944714161895550456580533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082F01AtanDown ^ 2)) * q11EdgeS003G004082F01AtanH1)) = q11EdgeS003G004082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F01AtanDown ^ 2) 0 5 q11EdgeS003G004082F01AtanH1 q11EdgeS003G004082F01AtanH0 q11EdgeS003G004082F01AtanH1_exact hBridge33
theorem q11EdgeS003G004082F01AtanP0_exact : (q11EdgeS003G004082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G004082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G004082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4c1db55353780aa0 : q11EdgeS003G004082F01AtanP1 = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G004082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F01AtanP1_exact : (q11EdgeS003G004082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G004082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G004082F01AtanP1 = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4c1db55353780aa0
  have hBridge2 : q11EdgeS003G004082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082F01AtanDown = N3.frac (61541231641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61541231641 : Int) * (61541231641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3787323191891219552881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F01AtanDown ^ 2) = (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) := pow_two q11EdgeS003G004082F01AtanDown
  have hBridge10 : (q11EdgeS003G004082F01AtanDown ^ 2) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3787323191891219552881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3787323191891219552881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F01AtanP0 * (q11EdgeS003G004082F01AtanDown ^ 2)) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3787323191891219552881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3787323191891219552881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F01AtanP0 * (q11EdgeS003G004082F01AtanDown ^ 2)) = q11EdgeS003G004082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F01AtanDown ^ 2) 0 q11EdgeS003G004082F01AtanP0 q11EdgeS003G004082F01AtanP1 q11EdgeS003G004082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a258e3cbf22007e1 : q11EdgeS003G004082F01AtanP2 = N3.frac (14343816959837095443591996617979409555400161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G004082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F01AtanP2_exact : (q11EdgeS003G004082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G004082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G004082F01AtanP2 = N3.frac (14343816959837095443591996617979409555400161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a258e3cbf22007e1
  have hBridge2 : q11EdgeS003G004082F01AtanP1 = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4c1db55353780aa0
  have hBridge3 : q11EdgeS003G004082F01AtanDown = N3.frac (61541231641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61541231641 : Int) * (61541231641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3787323191891219552881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F01AtanDown ^ 2) = (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) := pow_two q11EdgeS003G004082F01AtanDown
  have hBridge10 : (q11EdgeS003G004082F01AtanDown ^ 2) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3787323191891219552881 : Int) * (3787323191891219552881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (14343816959837095443591996617979409555400161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F01AtanP1 * (q11EdgeS003G004082F01AtanDown ^ 2)) = N3.frac (14343816959837095443591996617979409555400161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14343816959837095443591996617979409555400161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (14343816959837095443591996617979409555400161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F01AtanP1 * (q11EdgeS003G004082F01AtanDown ^ 2)) = q11EdgeS003G004082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F01AtanDown ^ 2) 1 q11EdgeS003G004082F01AtanP1 q11EdgeS003G004082F01AtanP2 q11EdgeS003G004082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0e0f9b44677eaa88 : q11EdgeS003G004082F01AtanP3 = N3.frac (54324670632233637293149322069102766952119702590061861485455413841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G004082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F01AtanP3_exact : (q11EdgeS003G004082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G004082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G004082F01AtanP3 = N3.frac (54324670632233637293149322069102766952119702590061861485455413841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0e0f9b44677eaa88
  have hBridge2 : q11EdgeS003G004082F01AtanP2 = N3.frac (14343816959837095443591996617979409555400161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a258e3cbf22007e1
  have hBridge3 : q11EdgeS003G004082F01AtanDown = N3.frac (61541231641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61541231641 : Int) * (61541231641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3787323191891219552881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F01AtanDown ^ 2) = (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) := pow_two q11EdgeS003G004082F01AtanDown
  have hBridge10 : (q11EdgeS003G004082F01AtanDown ^ 2) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14343816959837095443591996617979409555400161 : Int) * (3787323191891219552881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (54324670632233637293149322069102766952119702590061861485455413841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F01AtanP2 * (q11EdgeS003G004082F01AtanDown ^ 2)) = N3.frac (54324670632233637293149322069102766952119702590061861485455413841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54324670632233637293149322069102766952119702590061861485455413841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (54324670632233637293149322069102766952119702590061861485455413841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F01AtanP2 * (q11EdgeS003G004082F01AtanDown ^ 2)) = q11EdgeS003G004082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F01AtanDown ^ 2) 2 q11EdgeS003G004082F01AtanP2 q11EdgeS003G004082F01AtanP3 q11EdgeS003G004082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cd9c4ef46fd8bd6e : q11EdgeS003G004082F01AtanP4 = N3.frac (205745084977310295321893746712969879778825369975272118606000627863719815039036838825921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G004082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F01AtanP4_exact : (q11EdgeS003G004082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G004082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G004082F01AtanP4 = N3.frac (205745084977310295321893746712969879778825369975272118606000627863719815039036838825921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd9c4ef46fd8bd6e
  have hBridge2 : q11EdgeS003G004082F01AtanP3 = N3.frac (54324670632233637293149322069102766952119702590061861485455413841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0e0f9b44677eaa88
  have hBridge3 : q11EdgeS003G004082F01AtanDown = N3.frac (61541231641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61541231641 : Int) * (61541231641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3787323191891219552881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F01AtanDown ^ 2) = (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) := pow_two q11EdgeS003G004082F01AtanDown
  have hBridge10 : (q11EdgeS003G004082F01AtanDown ^ 2) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54324670632233637293149322069102766952119702590061861485455413841 : Int) * (3787323191891219552881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (205745084977310295321893746712969879778825369975272118606000627863719815039036838825921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F01AtanP3 * (q11EdgeS003G004082F01AtanDown ^ 2)) = N3.frac (205745084977310295321893746712969879778825369975272118606000627863719815039036838825921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (205745084977310295321893746712969879778825369975272118606000627863719815039036838825921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (205745084977310295321893746712969879778825369975272118606000627863719815039036838825921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F01AtanP3 * (q11EdgeS003G004082F01AtanDown ^ 2)) = q11EdgeS003G004082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F01AtanDown ^ 2) 3 q11EdgeS003G004082F01AtanP3 q11EdgeS003G004082F01AtanP4 q11EdgeS003G004082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_aee14236554654db : q11EdgeS003G004082F01AtanP5 = N3.frac (779223131952197032916608828390687057086550154146608260732950189239172323591884433749290246293235974613028401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G004082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F01AtanP5_exact : (q11EdgeS003G004082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G004082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G004082F01AtanP5 = N3.frac (779223131952197032916608828390687057086550154146608260732950189239172323591884433749290246293235974613028401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aee14236554654db
  have hBridge2 : q11EdgeS003G004082F01AtanP4 = N3.frac (205745084977310295321893746712969879778825369975272118606000627863719815039036838825921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd9c4ef46fd8bd6e
  have hBridge3 : q11EdgeS003G004082F01AtanDown = N3.frac (61541231641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61541231641 : Int) * (61541231641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3787323191891219552881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F01AtanDown ^ 2) = (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) := pow_two q11EdgeS003G004082F01AtanDown
  have hBridge10 : (q11EdgeS003G004082F01AtanDown ^ 2) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (205745084977310295321893746712969879778825369975272118606000627863719815039036838825921 : Int) * (3787323191891219552881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (779223131952197032916608828390687057086550154146608260732950189239172323591884433749290246293235974613028401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F01AtanP4 * (q11EdgeS003G004082F01AtanDown ^ 2)) = N3.frac (779223131952197032916608828390687057086550154146608260732950189239172323591884433749290246293235974613028401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (779223131952197032916608828390687057086550154146608260732950189239172323591884433749290246293235974613028401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (779223131952197032916608828390687057086550154146608260732950189239172323591884433749290246293235974613028401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F01AtanP4 * (q11EdgeS003G004082F01AtanDown ^ 2)) = q11EdgeS003G004082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F01AtanDown ^ 2) 4 q11EdgeS003G004082F01AtanP4 q11EdgeS003G004082F01AtanP5 q11EdgeS003G004082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_560a46ce0475ba7a : q11EdgeS003G004082F01AtanP6 = N3.frac (2951169839300667817419432489180943259124557670785143230763398751806436923782679831132659122542740712839961846758195029536574373281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G004082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F01AtanP6_exact : (q11EdgeS003G004082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G004082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G004082F01AtanP6 = N3.frac (2951169839300667817419432489180943259124557670785143230763398751806436923782679831132659122542740712839961846758195029536574373281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_560a46ce0475ba7a
  have hBridge2 : q11EdgeS003G004082F01AtanP5 = N3.frac (779223131952197032916608828390687057086550154146608260732950189239172323591884433749290246293235974613028401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aee14236554654db
  have hBridge3 : q11EdgeS003G004082F01AtanDown = N3.frac (61541231641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61541231641 : Int) * (61541231641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3787323191891219552881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F01AtanDown ^ 2) = (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanDown) := pow_two q11EdgeS003G004082F01AtanDown
  have hBridge10 : (q11EdgeS003G004082F01AtanDown ^ 2) = N3.frac (3787323191891219552881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (779223131952197032916608828390687057086550154146608260732950189239172323591884433749290246293235974613028401 : Int) * (3787323191891219552881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2951169839300667817419432489180943259124557670785143230763398751806436923782679831132659122542740712839961846758195029536574373281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F01AtanP5 * (q11EdgeS003G004082F01AtanDown ^ 2)) = N3.frac (2951169839300667817419432489180943259124557670785143230763398751806436923782679831132659122542740712839961846758195029536574373281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2951169839300667817419432489180943259124557670785143230763398751806436923782679831132659122542740712839961846758195029536574373281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2951169839300667817419432489180943259124557670785143230763398751806436923782679831132659122542740712839961846758195029536574373281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F01AtanP5 * (q11EdgeS003G004082F01AtanDown ^ 2)) = q11EdgeS003G004082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F01AtanDown ^ 2) 5 q11EdgeS003G004082F01AtanP5 q11EdgeS003G004082F01AtanP6 q11EdgeS003G004082F01AtanP5_exact hBridge19
def q11EdgeS003G004082F01AtanSeries : QI := ⟨((8644856503950797936338140573125780093122279620785025394279688602180776536513330546525234174171826868401704527462155689917785144204542724033390873716446915020799 : Rat) / (45045 * 2 ^ 520)), ((8644856504091418358404207421070909273114417220145863423162933319573018348769593572635869831592100776927207055916705237997044868064069006510425901361294491957249 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G004082F01AtanShifted : QI := ⟨((8644856503950797936338140573125780093122279620785025394279688602180776536513330546525234174171826868401704527462155689917785144204542724033390873716446915020799 : Rat) / (45045 * 2 ^ 520)), ((8644856504091418358404207421070909273114417220145863423162933319573018348769593572635869831592100776927207055916705237997044868064069006510425901361294491957249 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G004082F01AtanPositive : QI := ⟨((4467387043352709234810431444134807038318976444299106117257584745219376443899043724598338052188138389926867090970202309136313633541774204449187594350837458510298527372942874307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4467387043355391356522908725217848944037217886084868740521191751294846982852285016453352235979501962060792610455457314002944960307332436195913447842019130940104158872441874749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G004082F01AtanValue : QI := ⟨((1665631739471 : Rat) / 1099511627776), ((1665631739473 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_94a8577e8f3d35f4 : q11EdgeS003G004082F01AtanSeries.lo = N3.frac (8644856503950797936338140573125780093122279620785025394279688602180776536513330546525234174171826868401704527462155689917785144204542724033390873716446915020799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ffaf611818f0c861 : q11EdgeS003G004082F01AtanSeries.hi = N3.frac (8644856504091418358404207421070909273114417220145863423162933319573018348769593572635869831592100776927207055916705237997044868064069006510425901361294491957249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F01AtanSeries_exact : atser q11EdgeS003G004082F01AtanRatio = q11EdgeS003G004082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G004082F01AtanRatio q11EdgeS003G004082F01AtanDown q11EdgeS003G004082F01AtanUp q11EdgeS003G004082F01AtanH0 q11EdgeS003G004082F01AtanP6 q11EdgeS003G004082F01AtanSeries
    q11EdgeS003G004082F01AtanDown_exact q11EdgeS003G004082F01AtanUp_exact q11EdgeS003G004082F01AtanH0_exact q11EdgeS003G004082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F01AtanDown = N3.frac (61541231641) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G004082F01AtanUp = N3.frac (30770615821) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G004082F01AtanH0 = N3.frac (8938169778703419302820596479966682278296300298807019328332028262872873259687219418824862738698868200944714161895550456580533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7562253f488199bf
  have hBridge7 : q11EdgeS003G004082F01AtanP6 = N3.frac (2951169839300667817419432489180943259124557670785143230763398751806436923782679831132659122542740712839961846758195029536574373281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_560a46ce0475ba7a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (61541231641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61541231641 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G004082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (61541231641 : Int) * (8938169778703419302820596479966682278296300298807019328332028262872873259687219418824862738698868200944714161895550456580533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (550065976797772835953633052639418810050882243522180292441645585484818333409645917461094273812296702898867589271747246295625894124244653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanH0) = N3.frac (550065976797772835953633052639418810050882243522180292441645585484818333409645917461094273812296702898867589271747246295625894124244653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (61541231641 : Int) * (2951169839300667817419432489180943259124557670785143230763398751806436923782679831132659122542740712839961846758195029536574373281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (181618626692335143597803189671445655472661890489451917905773439849370201921365361431473738460694611131885554972948225227765160387710422184121 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanP6) = N3.frac (181618626692335143597803189671445655472661890489451917905773439849370201921365361431473738460694611131885554972948225227765160387710422184121) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (181618626692335143597803189671445655472661890489451917905773439849370201921365361431473738460694611131885554972948225227765160387710422184121 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (181618626692335143597803189671445655472661890489451917905773439849370201921365361431473738460694611131885554972948225227765160387710422184121 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanP6) / (13 : Rat)) = N3.frac (181618626692335143597803189671445655472661890489451917905773439849370201921365361431473738460694611131885554972948225227765160387710422184121) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((550065976797772835953633052639418810050882243522180292441645585484818333409645917461094273812296702898867589271747246295625894124244653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (181618626692335143597803189671445655472661890489451917905773439849370201921365361431473738460694611131885554972948225227765160387710422184121 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8644856503950797936338140573125780093122279620785025394279688602180776536513330546525234174171826868401704527462155689917785144204542724033390873716446915020799 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanH0) - ((q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanP6) / (13 : Rat))) = N3.frac (8644856503950797936338140573125780093122279620785025394279688602180776536513330546525234174171826868401704527462155689917785144204542724033390873716446915020799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((550065976797772835953633052639418810050882243522180292441645585484818333409645917461094273812296702898867589271747246295625894124244653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (181618626692335143597803189671445655472661890489451917905773439849370201921365361431473738460694611131885554972948225227765160387710422184121 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8644856503950799194955223551008325225898384043903417819826589694082567623523268702660733489233781588514712060075810833884681106735743552445952360549672650979329 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanH0) + ((q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanP6) / (13 : Rat))) = N3.frac (8644856503950799194955223551008325225898384043903417819826589694082567623523268702660733489233781588514712060075810833884681106735743552445952360549672650979329) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30770615821 : Int) * 1099511627776 - (61541231641 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G004082F01AtanUp - q11EdgeS003G004082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8644856503950799194955223551008325225898384043903417819826589694082567623523268702660733489233781588514712060075810833884681106735743552445952360549672650979329 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8644856504091418358404207421070909273114417220145863423162933319573018348769593572635869831592100776927207055916705237997044868064069006510425901361294491957249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanH0) + ((q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G004082F01AtanUp - q11EdgeS003G004082F01AtanDown)) = N3.frac (8644856504091418358404207421070909273114417220145863423162933319573018348769593572635869831592100776927207055916705237997044868064069006510425901361294491957249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G004082F01AtanSeries.lo = N3.frac (8644856503950797936338140573125780093122279620785025394279688602180776536513330546525234174171826868401704527462155689917785144204542724033390873716446915020799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94a8577e8f3d35f4
  have hBridge52 : q11EdgeS003G004082F01AtanSeries.hi = N3.frac (8644856504091418358404207421070909273114417220145863423162933319573018348769593572635869831592100776927207055916705237997044868064069006510425901361294491957249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffaf611818f0c861
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8644856503950797936338140573125780093122279620785025394279688602180776536513330546525234174171826868401704527462155689917785144204542724033390873716446915020799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8644856503950797936338140573125780093122279620785025394279688602180776536513330546525234174171826868401704527462155689917785144204542724033390873716446915020799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanH0) - ((q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanP6) / (13 : Rat))) = q11EdgeS003G004082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8644856504091418358404207421070909273114417220145863423162933319573018348769593572635869831592100776927207055916705237997044868064069006510425901361294491957249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8644856504091418358404207421070909273114417220145863423162933319573018348769593572635869831592100776927207055916705237997044868064069006510425901361294491957249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanH0) + ((q11EdgeS003G004082F01AtanDown * q11EdgeS003G004082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G004082F01AtanUp - q11EdgeS003G004082F01AtanDown)) = q11EdgeS003G004082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3d6e996c418cf7c6 : q11EdgeS003G004082F01AtanShifted.lo = N3.frac (8644856503950797936338140573125780093122279620785025394279688602180776536513330546525234174171826868401704527462155689917785144204542724033390873716446915020799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a0e626368b48061f : q11EdgeS003G004082F01AtanShifted.hi = N3.frac (8644856504091418358404207421070909273114417220145863423162933319573018348769593572635869831592100776927207055916705237997044868064069006510425901361294491957249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F01AtanShifted_exact : atanS q11EdgeS003G004082F01AtanReduced = q11EdgeS003G004082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G004082F01AtanReduced q11EdgeS003G004082F01AtanRatio q11EdgeS003G004082F01AtanIndex q11EdgeS003G004082F01AtanSeries q11EdgeS003G004082F01AtanShifted
    q11EdgeS003G004082F01AtanIndex_exact q11EdgeS003G004082F01AtanRatio_exact q11EdgeS003G004082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F01AtanSeries.lo = N3.frac (8644856503950797936338140573125780093122279620785025394279688602180776536513330546525234174171826868401704527462155689917785144204542724033390873716446915020799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94a8577e8f3d35f4
  have hBridge5 : q11EdgeS003G004082F01AtanSeries.hi = N3.frac (8644856504091418358404207421070909273114417220145863423162933319573018348769593572635869831592100776927207055916705237997044868064069006510425901361294491957249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffaf611818f0c861
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8644856503950797936338140573125780093122279620785025394279688602180776536513330546525234174171826868401704527462155689917785144204542724033390873716446915020799 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8644856503950797936338140573125780093122279620785025394279688602180776536513330546525234174171826868401704527462155689917785144204542724033390873716446915020799 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G004082F01AtanSeries.lo) = N3.frac (8644856503950797936338140573125780093122279620785025394279688602180776536513330546525234174171826868401704527462155689917785144204542724033390873716446915020799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8644856504091418358404207421070909273114417220145863423162933319573018348769593572635869831592100776927207055916705237997044868064069006510425901361294491957249 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8644856504091418358404207421070909273114417220145863423162933319573018348769593572635869831592100776927207055916705237997044868064069006510425901361294491957249 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G004082F01AtanSeries.hi) = N3.frac (8644856504091418358404207421070909273114417220145863423162933319573018348769593572635869831592100776927207055916705237997044868064069006510425901361294491957249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G004082F01AtanShifted.lo = N3.frac (8644856503950797936338140573125780093122279620785025394279688602180776536513330546525234174171826868401704527462155689917785144204542724033390873716446915020799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d6e996c418cf7c6
  have hBridge17 : q11EdgeS003G004082F01AtanShifted.hi = N3.frac (8644856504091418358404207421070909273114417220145863423162933319573018348769593572635869831592100776927207055916705237997044868064069006510425901361294491957249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0e626368b48061f
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (8644856503950797936338140573125780093122279620785025394279688602180776536513330546525234174171826868401704527462155689917785144204542724033390873716446915020799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8644856503950797936338140573125780093122279620785025394279688602180776536513330546525234174171826868401704527462155689917785144204542724033390873716446915020799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G004082F01AtanSeries.lo) = q11EdgeS003G004082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (8644856504091418358404207421070909273114417220145863423162933319573018348769593572635869831592100776927207055916705237997044868064069006510425901361294491957249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8644856504091418358404207421070909273114417220145863423162933319573018348769593572635869831592100776927207055916705237997044868064069006510425901361294491957249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G004082F01AtanSeries.hi) = q11EdgeS003G004082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G004082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2fb6171725d2b9e1 : q11EdgeS003G004082F01AtanPositive.lo = N3.frac (4467387043352709234810431444134807038318976444299106117257584745219376443899043724598338052188138389926867090970202309136313633541774204449187594350837458510298527372942874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62d6274171d6d19a : q11EdgeS003G004082F01AtanPositive.hi = N3.frac (4467387043355391356522908725217848944037217886084868740521191751294846982852285016453352235979501962060792610455457314002944960307332436195913447842019130940104158872441874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F01AtanPositive_exact : atanP q11EdgeS003G004082F01AtanMagnitude = q11EdgeS003G004082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G004082F01AtanMagnitude q11EdgeS003G004082F01AtanReduced q11EdgeS003G004082F01AtanShifted q11EdgeS003G004082F01AtanPositive
    q11EdgeS003G004082F01AtanReduced_exact q11EdgeS003G004082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F01AtanMagnitude = N3.frac (4898479027301885475941) (274174847175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt7 : (1 : Int) * 274174847175000000000 < (4898479027301885475941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4624304180126885475940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G004082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G004082F01AtanShifted.lo = N3.frac (8644856503950797936338140573125780093122279620785025394279688602180776536513330546525234174171826868401704527462155689917785144204542724033390873716446915020799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d6e996c418cf7c6
  have hBridge24 : q11EdgeS003G004082F01AtanShifted.hi = N3.frac (8644856504091418358404207421070909273114417220145863423162933319573018348769593572635869831592100776927207055916705237997044868064069006510425901361294491957249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0e626368b48061f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8644856504091418358404207421070909273114417220145863423162933319573018348769593572635869831592100776927207055916705237997044868064069006510425901361294491957249 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4467387043352709234810431444134807038318976444299106117257584745219376443899043724598338052188138389926867090970202309136313633541774204449187594350837458510298527372942874307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082F01AtanShifted.hi) = N3.frac (4467387043352709234810431444134807038318976444299106117257584745219376443899043724598338052188138389926867090970202309136313633541774204449187594350837458510298527372942874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8644856503950797936338140573125780093122279620785025394279688602180776536513330546525234174171826868401704527462155689917785144204542724033390873716446915020799 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4467387043355391356522908725217848944037217886084868740521191751294846982852285016453352235979501962060792610455457314002944960307332436195913447842019130940104158872441874749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082F01AtanShifted.lo) = N3.frac (4467387043355391356522908725217848944037217886084868740521191751294846982852285016453352235979501962060792610455457314002944960307332436195913447842019130940104158872441874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G004082F01AtanPositive.lo = N3.frac (4467387043352709234810431444134807038318976444299106117257584745219376443899043724598338052188138389926867090970202309136313633541774204449187594350837458510298527372942874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fb6171725d2b9e1
  have hBridge46 : q11EdgeS003G004082F01AtanPositive.hi = N3.frac (4467387043355391356522908725217848944037217886084868740521191751294846982852285016453352235979501962060792610455457314002944960307332436195913447842019130940104158872441874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62d6274171d6d19a
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4467387043352709234810431444134807038318976444299106117257584745219376443899043724598338052188138389926867090970202309136313633541774204449187594350837458510298527372942874307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4467387043352709234810431444134807038318976444299106117257584745219376443899043724598338052188138389926867090970202309136313633541774204449187594350837458510298527372942874307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082F01AtanShifted.hi) = q11EdgeS003G004082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4467387043355391356522908725217848944037217886084868740521191751294846982852285016453352235979501962060792610455457314002944960307332436195913447842019130940104158872441874749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4467387043355391356522908725217848944037217886084868740521191751294846982852285016453352235979501962060792610455457314002944960307332436195913447842019130940104158872441874749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082F01AtanShifted.lo) = q11EdgeS003G004082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G004082F01AtanValue_exact : atanI q11EdgeS003G004082F01AtanArgument = q11EdgeS003G004082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G004082F01AtanArgument q11EdgeS003G004082F01AtanMagnitude q11EdgeS003G004082F01AtanPositive q11EdgeS003G004082F01AtanValue
    q11EdgeS003G004082F01AtanMagnitude_exact q11EdgeS003G004082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F01AtanArgument = N3.frac (4898479027301885475941) (274174847175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt7 : (0 : Int) * 274174847175000000000 ≤ (4898479027301885475941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4898479027301885475941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G004082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082F01AtanPositive.lo = N3.frac (4467387043352709234810431444134807038318976444299106117257584745219376443899043724598338052188138389926867090970202309136313633541774204449187594350837458510298527372942874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fb6171725d2b9e1
  have hBridge10 : q11EdgeS003G004082F01AtanPositive.hi = N3.frac (4467387043355391356522908725217848944037217886084868740521191751294846982852285016453352235979501962060792610455457314002944960307332436195913447842019130940104158872441874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62d6274171d6d19a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1665631739471 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4467387043352709234810431444134807038318976444299106117257584745219376443899043724598338052188138389926867090970202309136313633541774204449187594350837458510298527372942874307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 894533270573466793875854809485442697844192482845096113509353657255847485412797992831665291832803426609666330574510006625907912146848076119663260769597405120112748749737951232 rfl
  have hInt13 : (4467387043352709234810431444134807038318976444299106117257584745219376443899043724598338052188138389926867090970202309136313633541774204449187594350837458510298527372942874307 : Int) * 1099511627776 < ((1665631739471 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2054464328080167416819027788386541378387780336435100955336143536261959451768173313662672734343603628567567483156008861346295914275340074482080409735671433279887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G004082F01AtanPositive.lo) = N3.frac (1665631739471) 1099511627776 := root129_rdn_cert (1665631739471 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1665631739473 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4467387043355391356522908725217848944037217886084868740521191751294846982852285016453352235979501962060792610455457314002944960307332436195913447842019130940104158872441874749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 894559681899080556215070197498228695657225829673283835862390253348388507035562494347523633258838173411568548204603016327192606883442856029972705297939556025878453218101428223 rfl
  have hInt17 : (4467387043355391356522908725217848944037217886084868740521191751294846982852285016453352235979501962060792610455457314002944960307332436195913447842019130940104158872441874749 : Int) * 1099511627776 ≤ (1665631739473 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2054437916754553654479812400373755380574746989606913232983106940169418430145408812146814392917568881765665265525915851645011219538745294571770965207329282374121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G004082F01AtanPositive.hi) = N3.frac (1665631739473) 1099511627776 := root129_rup_cert (1665631739473 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G004082F01AtanValue.lo = N3.frac (1665631739471) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G004082F01AtanValue.hi = N3.frac (1665631739473) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1665631739471 : Int) * 1099511627776 = (1665631739471 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G004082F01AtanPositive.lo) = q11EdgeS003G004082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1665631739473 : Int) * 1099511627776 = (1665631739473 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G004082F01AtanPositive.hi) = q11EdgeS003G004082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G004082F01 : EV := ⟨⟨((1891436074049 : Rat) / 1099511627776), ((945718037027 : Rat) / 549755813888)⟩, ⟨((2986741676613 : Rat) / 2199023255552), ((2986741676615 : Rat) / 2199023255552)⟩, ⟨((1665631739471 : Rat) / 1099511627776), ((1665631739473 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G004082F01AtU_exact : edge q11EdgeS003G004082F01U q11EdgeS003G004082Y = q11EdgeS003G004082F01 := by
  refine q11Edge082_exact q11EdgeS003G004082F01U q11EdgeS003G004082Y q11EdgeS003G004082F01LogArgument q11EdgeS003G004082F01AtanArgument q11EdgeS003G004082F01LogValue q11EdgeS003G004082F01AtanValue q11EdgeS003G004082F01
    q11EdgeS003G004082F01LogArgument_exact q11EdgeS003G004082F01AtanArgument_exact q11EdgeS003G004082F01LogValue_exact q11EdgeS003G004082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F01U = N3.frac (4898479027301885475941) (1261467645059924045000) := rfl
  have hBridge5 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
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
  have hInt17 : 0 < (1261467645059924045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261467645059924044999 rfl
  have hInt18 : (0 : Int) * 1261467645059924045000 ≤ (4898479027301885475941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4898479027301885475941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G004082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252293529011984809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252293529011984808 rfl
  have hInt22 : (0 : Int) * 252293529011984809 ≤ (54834969435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54834969435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G004082F01LogValue.lo = N3.frac (2986741676613) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G004082F01LogValue.hi = N3.frac (2986741676615) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2986741676613 : Int) * (2199023255552 : Int) = (2986741676613 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F01LogValue.lo) = N3.frac (2986741676613) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2986741676615 : Int) * (2199023255552 : Int) = (2986741676615 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F01LogValue.hi) = N3.frac (2986741676615) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G004082F01AtanValue.lo = N3.frac (1665631739471) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G004082F01AtanValue.hi = N3.frac (1665631739473) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2986741676613 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (787718421061 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F01LogValue.lo) - (1 : Rat)) = N3.frac (787718421061) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4898479027301885475941 : Int) * (787718421061 : Int) * (2773996687613188983561744547840000 : Int) = (3858622164986664338096493023193401 : Int) * 1261467645059924045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F01LogValue.lo) - (1 : Rat))) = N3.frac (3858622164986664338096493023193401) (2773996687613188983561744547840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (54834969435000000 : Int) * (1665631739471 : Int) * (4334369824395607786815225856 : Int) = (1427107273810283876076328125 : Int) * 252293529011984809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G004082Y * q11EdgeS003G004082F01AtanValue.lo) = N3.frac (1427107273810283876076328125) (4334369824395607786815225856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3858622164986664338096493023193401 : Int) * 4334369824395607786815225856 + (1427107273810283876076328125 : Int) * 2773996687613188983561744547840000) * (2773996687613188983561744547840000 : Int) = (4771970820225246018785343023193401 : Int) * 2773996687613188983561744547840000 * 4334369824395607786815225856 := rfl
  have hBridge57 : ((q11EdgeS003G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F01AtanValue.lo)) = N3.frac (4771970820225246018785343023193401) (2773996687613188983561744547840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2986741676615 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (787718421063 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F01LogValue.hi) - (1 : Rat)) = N3.frac (787718421063) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4898479027301885475941 : Int) * (787718421063 : Int) * (2773996687613188983561744547840000 : Int) = (3858622164996461296151096794145283 : Int) * 1261467645059924045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F01LogValue.hi) - (1 : Rat))) = N3.frac (3858622164996461296151096794145283) (2773996687613188983561744547840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (54834969435000000 : Int) * (1665631739473 : Int) * (4334369824395607786815225856 : Int) = (1427107273811997468871171875 : Int) * 252293529011984809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G004082Y * q11EdgeS003G004082F01AtanValue.hi) = N3.frac (1427107273811997468871171875) (4334369824395607786815225856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3858622164996461296151096794145283 : Int) * 4334369824395607786815225856 + (1427107273811997468871171875 : Int) * 2773996687613188983561744547840000) * (2773996687613188983561744547840000 : Int) = (4771970820236139676228646794145283 : Int) * 2773996687613188983561744547840000 * 4334369824395607786815225856 := rfl
  have hBridge77 : ((q11EdgeS003G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F01AtanValue.hi)) = N3.frac (4771970820236139676228646794145283) (2773996687613188983561744547840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2773996687613188983561744547840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1891436074049 : Int) * 2773996687613188983561744547840000 ≤ (4771970820225246018785343023193401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1413673703613077409980992167346176 rfl
  have hInt80 : (4771970820225246018785343023193401 : Int) * 1099511627776 < ((1891436074049 : Int)+1) * 2773996687613188983561744547840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1360322984000111573580752380493823 rfl
  have hBridge81 : (rdn ((q11EdgeS003G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F01AtanValue.lo))) = N3.frac (1891436074049) 1099511627776 := root129_rdn_cert (1891436074049 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2773996687613188983561744547840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1891436074054 : Int)-1) * 2773996687613188983561744547840000 < (4771970820236139676228646794145283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2295389981081389106276856766660607 rfl
  have hInt84 : (4771970820236139676228646794145283 : Int) * 1099511627776 ≤ (1891436074054 : Int) * 2773996687613188983561744547840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 478606706531799877284887781179392 rfl
  have hBridge85 : (rup ((q11EdgeS003G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F01AtanValue.hi))) = N3.frac (1891436074054) 1099511627776 := root129_rup_cert (1891436074054 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G004082F01.g.lo = N3.frac (1891436074049) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1891436074049 : Int) * 1099511627776 = (1891436074049 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F01AtanValue.lo))) = q11EdgeS003G004082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G004082F01.g.hi = N3.frac (945718037027) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1891436074054 : Int) * 549755813888 = (945718037027 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F01AtanValue.hi))) = q11EdgeS003G004082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G004082F01.l.lo = N3.frac (2986741676613) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2986741676613 : Int) * 2199023255552 = (2986741676613 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F01LogValue.lo) = q11EdgeS003G004082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G004082F01.l.hi = N3.frac (2986741676615) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2986741676615 : Int) * 2199023255552 = (2986741676615 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F01LogValue.hi) = q11EdgeS003G004082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G004082F01.a.lo = N3.frac (1665631739471) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1665631739471 : Int) * 1099511627776 = (1665631739471 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G004082F01AtanValue.lo = q11EdgeS003G004082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G004082F01.a.hi = N3.frac (1665631739473) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1665631739473 : Int) * 1099511627776 = (1665631739473 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G004082F01AtanValue.hi = q11EdgeS003G004082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G004082F01_exact : edge (q11EdgeS003G004082X + frequencyEdge 1) q11EdgeS003G004082Y = q11EdgeS003G004082F01 := by
  rw [q11EdgeS003G004082F01U_exact]
  exact q11EdgeS003G004082F01AtU_exact

end Li2Lean.P0.Q11Data
end
