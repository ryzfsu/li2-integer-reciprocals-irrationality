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
def q11EdgeS003G004082F02U : Rat := ((6159946672361809520941 : Rat) / 1261467645059924045000)
def q11EdgeS003G004082F02LogArgument : Rat := ((38020114853164764898448385646147555917525481 : Rat) / 1591300619533030512853638941169162025000000)
def q11EdgeS003G004082F02AtanArgument : Rat := ((6159946672361809520941 : Rat) / 274174847175000000000)
theorem q11EdgeS003G004082F02U_exact : q11EdgeS003G004082X + frequencyEdge 2 = q11EdgeS003G004082F02U := by
  have hBridge1 : q11EdgeS003G004082X = N3.frac (3006277559711999408441) (1261467645059924045000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006277559711999408441 : Int) * 2 + (5 : Int) * 1261467645059924045000) * (1261467645059924045000 : Int) = (6159946672361809520941 : Int) * 1261467645059924045000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G004082X + frequencyEdge 2) = N3.frac (6159946672361809520941) (1261467645059924045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G004082F02U = N3.frac (6159946672361809520941) (1261467645059924045000) := rfl
  have hInt9 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6159946672361809520941 : Int) * 1261467645059924045000 = (6159946672361809520941 : Int) * 1261467645059924045000 := rfl
  have hBridge12 : (q11EdgeS003G004082X + frequencyEdge 2) = q11EdgeS003G004082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G004082F02LogArgument_exact : q11EdgeS003G004082F02U ^ 2 + q11EdgeS003G004082Y ^ 2 = q11EdgeS003G004082F02LogArgument := by
  have hBridge1 : q11EdgeS003G004082F02U = N3.frac (6159946672361809520941) (1261467645059924045000) := rfl
  have hInt2 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6159946672361809520941 : Int) * (6159946672361809520941 : Int) * (1591300619533030512853638941169162025000000 : Int) = (37944943006341330292967760646147555917525481 : Int) * 1261467645059924045000 * 1261467645059924045000 := rfl
  have hBridge6 : (q11EdgeS003G004082F02U * q11EdgeS003G004082F02U) = N3.frac (37944943006341330292967760646147555917525481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F02U ^ 2) = (q11EdgeS003G004082F02U * q11EdgeS003G004082F02U) := pow_two q11EdgeS003G004082F02U
  have hBridge8 : (q11EdgeS003G004082F02U ^ 2) = N3.frac (37944943006341330292967760646147555917525481) (1591300619533030512853638941169162025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((37944943006341330292967760646147555917525481 : Int) * 63652024781321220514145557646766481 + (3006873872937384219225000000000000 : Int) * 1591300619533030512853638941169162025000000) * (1591300619533030512853638941169162025000000 : Int) = (38020114853164764898448385646147555917525481 : Int) * 1591300619533030512853638941169162025000000 * 63652024781321220514145557646766481 := rfl
  have hBridge21 : ((q11EdgeS003G004082F02U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = N3.frac (38020114853164764898448385646147555917525481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G004082F02LogArgument = N3.frac (38020114853164764898448385646147555917525481) (1591300619533030512853638941169162025000000) := rfl
  have hInt23 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38020114853164764898448385646147555917525481 : Int) * 1591300619533030512853638941169162025000000 = (38020114853164764898448385646147555917525481 : Int) * 1591300619533030512853638941169162025000000 := rfl
  have hBridge26 : ((q11EdgeS003G004082F02U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = q11EdgeS003G004082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G004082F02AtanArgument_exact : q11EdgeS003G004082F02U / q11EdgeS003G004082Y = q11EdgeS003G004082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G004082F02U = N3.frac (6159946672361809520941) (1261467645059924045000) := rfl
  have hBridge2 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (54834969435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6159946672361809520941 : Int) * 252293529011984809 * (274174847175000000000 : Int) = (6159946672361809520941 : Int) * 1261467645059924045000 * (54834969435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G004082F02U / q11EdgeS003G004082Y) = N3.frac (6159946672361809520941) (274174847175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G004082F02AtanArgument = N3.frac (6159946672361809520941) (274174847175000000000) := rfl
  have hInt10 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6159946672361809520941 : Int) * 274174847175000000000 = (6159946672361809520941 : Int) * 274174847175000000000 := rfl
  have hBridge13 : (q11EdgeS003G004082F02U / q11EdgeS003G004082Y) = q11EdgeS003G004082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G004082F02LogK : Int := 5
def q11EdgeS003G004082F02LogDown : Rat := ((820939288931 : Rat) / 1099511627776)
def q11EdgeS003G004082F02LogUp : Rat := ((205234822233 : Rat) / 274877906944)
def q11EdgeS003G004082F02LogY : Rat := ((-278572338845 : Rat) / 1920450916707)
theorem q11EdgeS003G004082F02LogK_exact : logRed q11EdgeS003G004082F02LogArgument = q11EdgeS003G004082F02LogK := by
  have hBridge1 : q11EdgeS003G004082F02LogArgument = N3.frac (38020114853164764898448385646147555917525481) (1591300619533030512853638941169162025000000) := rfl
  have hInt2 : (1591300619533030512853638941169162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (526329741108256864621445220487019897472921 : Int) * 38020114853164764898448385646147555917525481 + (-12575321697194269734851483672668993255118621 : Int) * 1591300619533030512853638941169162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G004082F02LogArgument.num = (38020114853164764898448385646147555917525481 : Int) ∧ q11EdgeS003G004082F02LogArgument.den = (1591300619533030512853638941169162025000000 : Nat) := N3.canonical hInt2 (526329741108256864621445220487019897472921) (-12575321697194269734851483672668993255118621) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 38020114853164764898448385646147555917525481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (38020114853164764898448385646147555917525481 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 38020114853164764898448385646147555917525481 = 144 := N3.log2 hInt5 hInt6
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
  have hInt21 : (38020114853164764898448385646147555917525481 : Int) * 1 * (25460809912528488205658223058706592400000000 : Int) = (38020114853164764898448385646147555917525481 : Int) * 1591300619533030512853638941169162025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G004082F02LogArgument / pow2z (4 : Int)) = N3.frac (38020114853164764898448385646147555917525481) (25460809912528488205658223058706592400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25460809912528488205658223058706592400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25460809912528488205658223058706592399999999 rfl
  have hInt41 : (4 : Int) * 25460809912528488205658223058706592400000000 < (38020114853164764898448385646147555917525481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12217104909380341872712264703616298152576442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G004082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G004082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G004082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 38020114853164764898448385646147555917525481 : Int) - (Nat.log2 1591300619533030512853638941169162025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G004082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G004082F02LogDown_exact : rdn (q11EdgeS003G004082F02LogArgument / pow2z q11EdgeS003G004082F02LogK) = q11EdgeS003G004082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G004082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G004082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F02LogArgument = N3.frac (38020114853164764898448385646147555917525481) (1591300619533030512853638941169162025000000) := rfl
  have hInt10 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50921619825056976411316446117413184800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38020114853164764898448385646147555917525481 : Int) * 1 * (50921619825056976411316446117413184800000000 : Int) = (38020114853164764898448385646147555917525481 : Int) * 1591300619533030512853638941169162025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F02LogArgument / pow2z q11EdgeS003G004082F02LogK) = N3.frac (38020114853164764898448385646147555917525481) (50921619825056976411316446117413184800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50921619825056976411316446117413184800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (820939288931 : Int) * 50921619825056976411316446117413184800000000 ≤ (38020114853164764898448385646147555917525481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36679046954368381259937083526325371467360256 rfl
  have hInt18 : (38020114853164764898448385646147555917525481 : Int) * 1099511627776 < ((820939288931 : Int)+1) * 50921619825056976411316446117413184800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14242572870688595151379362591087813332639743 rfl
  have hBridge19 : (rdn (q11EdgeS003G004082F02LogArgument / pow2z q11EdgeS003G004082F02LogK)) = N3.frac (820939288931) 1099511627776 := root129_rdn_cert (820939288931 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082F02LogDown = N3.frac (820939288931) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (820939288931 : Int) * 1099511627776 = (820939288931 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G004082F02LogArgument / pow2z q11EdgeS003G004082F02LogK)) = q11EdgeS003G004082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082F02LogUp_exact : rup (q11EdgeS003G004082F02LogArgument / pow2z q11EdgeS003G004082F02LogK) = q11EdgeS003G004082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G004082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G004082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F02LogArgument = N3.frac (38020114853164764898448385646147555917525481) (1591300619533030512853638941169162025000000) := rfl
  have hInt10 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50921619825056976411316446117413184800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38020114853164764898448385646147555917525481 : Int) * 1 * (50921619825056976411316446117413184800000000 : Int) = (38020114853164764898448385646147555917525481 : Int) * 1591300619533030512853638941169162025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F02LogArgument / pow2z q11EdgeS003G004082F02LogK) = N3.frac (38020114853164764898448385646147555917525481) (50921619825056976411316446117413184800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50921619825056976411316446117413184800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((820939288932 : Int)-1) * 50921619825056976411316446117413184800000000 < (38020114853164764898448385646147555917525481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36679046954368381259937083526325371467360255 rfl
  have hInt18 : (38020114853164764898448385646147555917525481 : Int) * 1099511627776 ≤ (820939288932 : Int) * 50921619825056976411316446117413184800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14242572870688595151379362591087813332639744 rfl
  have hBridge19 : (rup (q11EdgeS003G004082F02LogArgument / pow2z q11EdgeS003G004082F02LogK)) = N3.frac (820939288932) 1099511627776 := root129_rup_cert (820939288932 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082F02LogUp = N3.frac (205234822233) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (820939288932 : Int) * 274877906944 = (205234822233 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G004082F02LogArgument / pow2z q11EdgeS003G004082F02LogK)) = q11EdgeS003G004082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082F02LogY_exact : logCoordinate q11EdgeS003G004082F02LogDown = q11EdgeS003G004082F02LogY := by
  have hBridge1 : q11EdgeS003G004082F02LogDown = N3.frac (820939288931) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((820939288931 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-278572338845 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G004082F02LogDown - (1 : Rat)) = N3.frac (-278572338845) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((820939288931 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1920450916707 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G004082F02LogDown + (1 : Rat)) = N3.frac (1920450916707) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-278572338845 : Int) * 1099511627776 * (1920450916707 : Int) = (-278572338845 : Int) * 1099511627776 * (1920450916707 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G004082F02LogDown - (1 : Rat)) / (q11EdgeS003G004082F02LogDown + (1 : Rat))) = N3.frac (-278572338845) (1920450916707) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G004082F02LogDown = ((q11EdgeS003G004082F02LogDown - (1 : Rat)) / (q11EdgeS003G004082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G004082F02LogDown = N3.frac (-278572338845) (1920450916707) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G004082F02LogY = N3.frac (-278572338845) (1920450916707) := rfl
  have hInt23 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-278572338845 : Int) * 1920450916707 = (-278572338845 : Int) * 1920450916707 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G004082F02LogDown = q11EdgeS003G004082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G004082F02LogH0 : Rat := ((17639072477637313688024914368689290323105151155640611581549369584264454582970377551619958441997665924863481641547226699877716 : Rat) / 17514655075795323449676017813532788558958614726099220632018663689755101884040416558107228507434398811997939917927618275952391)
def q11EdgeS003G004082F02LogH1 : Rat := ((1603264391405962196922232473449366818868083690872752648511003633097372021881629201396821817367708133 : Rat) / 4748923408642649212787883352343737966617058835383735897941470323851174707932416499175126629768599759)
def q11EdgeS003G004082F02LogH2 : Rat := ((1307297401263664516870557130841388831325866294235886475931069917539874365216 : Rat) / 6438115236514311270281194424142616034967697991530629947574767350105317227955)
def q11EdgeS003G004082F02LogH3 : Rat := ((50705432941496220258452166449058011269006917705037 : Rat) / 349126100650125168774586418731376426254026121286559)
def q11EdgeS003G004082F02LogH4 : Rat := ((1528439699630166097495132 : Rat) / 13523149652762774389654113)
def q11EdgeS003G004082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082F02LogP1 : Rat := ((77602547969573495934025 : Rat) / 3688131723480756651723849)
def q11EdgeS003G004082F02LogP2 : Rat := ((6022155451369955516421731941076793207152700625 : Rat) / 13602315609745136445763107223300380243663355374801)
def q11EdgeS003G004082F02LogP3 : Rat := ((467334607295165501393940778296184308756116815944046593980735576265625 : Rat) / 50167131713098529378814502006306098973774270063875038552530654676145329049)
def q11EdgeS003G004082F02LogP4 : Rat := ((36266356280464872660830173131763712416036167599709058028652939232611123840432626230875390625 : Rat) / 185022989947116203095631818922483297400664629950015684335381960669526287322042201266563375185789601)
def q11EdgeS003G004082F02LogP5 : Rat := ((2814361652936418306150298804828093937511070870642981917438120881803942029547940262000629023878534988064871103515625 : Rat) / 682389158797220394143221473254524229569816158159709894753973909990458514962613632134047863926015538129789866932244867894249)
def q11EdgeS003G004082F02LogP6 : Rat := ((218401635175726556274913204825779302599648694619883949693928740186463351171540257928212791882778611797935746745502159084317550820556640625 : Rat) / 2516741104319376187018184095928211219261881475586965459251552766151387489865243034046377040934808980308767453696983989904515898150842086780483244401)
theorem q11EdgeS003G004082F02LogH6_exact : hsum (q11EdgeS003G004082F02LogY ^ 2) 6 0 = q11EdgeS003G004082F02LogH6 := by
  have hBridge1 : q11EdgeS003G004082F02LogY = N3.frac (-278572338845) (1920450916707) := rfl
  have hInt2 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278572338845 : Int) * (-278572338845 : Int) * (3688131723480756651723849 : Int) = (77602547969573495934025 : Int) * 1920450916707 * 1920450916707 := rfl
  have hBridge6 : (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) = N3.frac (77602547969573495934025) (3688131723480756651723849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F02LogY ^ 2) = (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) := pow_two q11EdgeS003G004082F02LogY
  have hBridge8 : (q11EdgeS003G004082F02LogY ^ 2) = N3.frac (77602547969573495934025) (3688131723480756651723849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G004082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G004082F02LogH5_exact : hsum (q11EdgeS003G004082F02LogY ^ 2) 5 1 = q11EdgeS003G004082F02LogH5 := by
  have hBridge1 : q11EdgeS003G004082F02LogY = N3.frac (-278572338845) (1920450916707) := rfl
  have hInt2 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278572338845 : Int) * (-278572338845 : Int) * (3688131723480756651723849 : Int) = (77602547969573495934025 : Int) * 1920450916707 * 1920450916707 := rfl
  have hBridge6 : (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) = N3.frac (77602547969573495934025) (3688131723480756651723849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F02LogY ^ 2) = (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) := pow_two q11EdgeS003G004082F02LogY
  have hBridge8 : (q11EdgeS003G004082F02LogY ^ 2) = N3.frac (77602547969573495934025) (3688131723480756651723849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77602547969573495934025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3688131723480756651723849 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G004082F02LogY ^ 2) * q11EdgeS003G004082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082F02LogY ^ 2) * q11EdgeS003G004082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082F02LogY ^ 2) * q11EdgeS003G004082F02LogH6)) = q11EdgeS003G004082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F02LogY ^ 2) 5 0 q11EdgeS003G004082F02LogH6 q11EdgeS003G004082F02LogH5 q11EdgeS003G004082F02LogH6_exact hBridge32
theorem q11EdgeS003G004082F02LogH4_exact : hsum (q11EdgeS003G004082F02LogY ^ 2) 4 2 = q11EdgeS003G004082F02LogH4 := by
  have hBridge1 : q11EdgeS003G004082F02LogY = N3.frac (-278572338845) (1920450916707) := rfl
  have hInt2 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278572338845 : Int) * (-278572338845 : Int) * (3688131723480756651723849 : Int) = (77602547969573495934025 : Int) * 1920450916707 * 1920450916707 := rfl
  have hBridge6 : (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) = N3.frac (77602547969573495934025) (3688131723480756651723849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F02LogY ^ 2) = (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) := pow_two q11EdgeS003G004082F02LogY
  have hBridge8 : (q11EdgeS003G004082F02LogY ^ 2) = N3.frac (77602547969573495934025) (3688131723480756651723849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F02LogH4 = N3.frac (1528439699630166097495132) (13523149652762774389654113) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40569448958288323168962339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77602547969573495934025 : Int) * (1 : Int) * (40569448958288323168962339 : Int) = (77602547969573495934025 : Int) * 3688131723480756651723849 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G004082F02LogY ^ 2) * q11EdgeS003G004082F02LogH5) = N3.frac (77602547969573495934025) (40569448958288323168962339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40569448958288323168962339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13523149652762774389654113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40569448958288323168962339 + (77602547969573495934025 : Int) * 9) * (13523149652762774389654113 : Int) = (1528439699630166097495132 : Int) * 9 * 40569448958288323168962339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082F02LogY ^ 2) * q11EdgeS003G004082F02LogH5)) = N3.frac (1528439699630166097495132) (13523149652762774389654113) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13523149652762774389654113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13523149652762774389654113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1528439699630166097495132 : Int) * 13523149652762774389654113 = (1528439699630166097495132 : Int) * 13523149652762774389654113 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082F02LogY ^ 2) * q11EdgeS003G004082F02LogH5)) = q11EdgeS003G004082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F02LogY ^ 2) 4 1 q11EdgeS003G004082F02LogH5 q11EdgeS003G004082F02LogH4 q11EdgeS003G004082F02LogH5_exact hBridge32
theorem q11EdgeS003G004082F02LogH3_exact : hsum (q11EdgeS003G004082F02LogY ^ 2) 3 3 = q11EdgeS003G004082F02LogH3 := by
  have hBridge1 : q11EdgeS003G004082F02LogY = N3.frac (-278572338845) (1920450916707) := rfl
  have hInt2 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278572338845 : Int) * (-278572338845 : Int) * (3688131723480756651723849 : Int) = (77602547969573495934025 : Int) * 1920450916707 * 1920450916707 := rfl
  have hBridge6 : (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) = N3.frac (77602547969573495934025) (3688131723480756651723849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F02LogY ^ 2) = (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) := pow_two q11EdgeS003G004082F02LogY
  have hBridge8 : (q11EdgeS003G004082F02LogY ^ 2) = N3.frac (77602547969573495934025) (3688131723480756651723849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F02LogH3 = N3.frac (50705432941496220258452166449058011269006917705037) (349126100650125168774586418731376426254026121286559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F02LogH4 = N3.frac (1528439699630166097495132) (13523149652762774389654113) := rfl
  have hInt19 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13523149652762774389654113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49875157235732166967798059818768060893432303040937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77602547969573495934025 : Int) * (1528439699630166097495132 : Int) * (49875157235732166967798059818768060893432303040937 : Int) = (118610815109150470093443804327135767939230666300 : Int) * 3688131723480756651723849 * 13523149652762774389654113 := rfl
  have hBridge23 : ((q11EdgeS003G004082F02LogY ^ 2) * q11EdgeS003G004082F02LogH4) = N3.frac (118610815109150470093443804327135767939230666300) (49875157235732166967798059818768060893432303040937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49875157235732166967798059818768060893432303040937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (349126100650125168774586418731376426254026121286559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49875157235732166967798059818768060893432303040937 + (118610815109150470093443804327135767939230666300 : Int) * 7) * (349126100650125168774586418731376426254026121286559 : Int) = (50705432941496220258452166449058011269006917705037 : Int) * 7 * 49875157235732166967798059818768060893432303040937 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082F02LogY ^ 2) * q11EdgeS003G004082F02LogH4)) = N3.frac (50705432941496220258452166449058011269006917705037) (349126100650125168774586418731376426254026121286559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (349126100650125168774586418731376426254026121286559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (349126100650125168774586418731376426254026121286559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50705432941496220258452166449058011269006917705037 : Int) * 349126100650125168774586418731376426254026121286559 = (50705432941496220258452166449058011269006917705037 : Int) * 349126100650125168774586418731376426254026121286559 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082F02LogY ^ 2) * q11EdgeS003G004082F02LogH4)) = q11EdgeS003G004082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F02LogY ^ 2) 3 2 q11EdgeS003G004082F02LogH4 q11EdgeS003G004082F02LogH3 q11EdgeS003G004082F02LogH4_exact hBridge32
theorem q11EdgeS003G004082F02LogH2_exact : hsum (q11EdgeS003G004082F02LogY ^ 2) 2 4 = q11EdgeS003G004082F02LogH2 := by
  have hBridge1 : q11EdgeS003G004082F02LogY = N3.frac (-278572338845) (1920450916707) := rfl
  have hInt2 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278572338845 : Int) * (-278572338845 : Int) * (3688131723480756651723849 : Int) = (77602547969573495934025 : Int) * 1920450916707 * 1920450916707 := rfl
  have hBridge6 : (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) = N3.frac (77602547969573495934025) (3688131723480756651723849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F02LogY ^ 2) = (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) := pow_two q11EdgeS003G004082F02LogY
  have hBridge8 : (q11EdgeS003G004082F02LogY ^ 2) = N3.frac (77602547969573495934025) (3688131723480756651723849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F02LogH2 = N3.frac (1307297401263664516870557130841388831325866294235886475931069917539874365216) (6438115236514311270281194424142616034967697991530629947574767350105317227955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F02LogH3 = N3.frac (50705432941496220258452166449058011269006917705037) (349126100650125168774586418731376426254026121286559) := rfl
  have hInt19 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (349126100650125168774586418731376426254026121286559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1287623047302862254056238884828523206993539598306125989514953470021063445591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77602547969573495934025 : Int) * (50705432941496220258452166449058011269006917705037 : Int) * (1287623047302862254056238884828523206993539598306125989514953470021063445591 : Int) = (3934870792160452562863649202573124866465339185952097283223289503762183925 : Int) * 3688131723480756651723849 * 349126100650125168774586418731376426254026121286559 := rfl
  have hBridge23 : ((q11EdgeS003G004082F02LogY ^ 2) * q11EdgeS003G004082F02LogH3) = N3.frac (3934870792160452562863649202573124866465339185952097283223289503762183925) (1287623047302862254056238884828523206993539598306125989514953470021063445591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1287623047302862254056238884828523206993539598306125989514953470021063445591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6438115236514311270281194424142616034967697991530629947574767350105317227955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1287623047302862254056238884828523206993539598306125989514953470021063445591 + (3934870792160452562863649202573124866465339185952097283223289503762183925 : Int) * 5) * (6438115236514311270281194424142616034967697991530629947574767350105317227955 : Int) = (1307297401263664516870557130841388831325866294235886475931069917539874365216 : Int) * 5 * 1287623047302862254056238884828523206993539598306125989514953470021063445591 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082F02LogY ^ 2) * q11EdgeS003G004082F02LogH3)) = N3.frac (1307297401263664516870557130841388831325866294235886475931069917539874365216) (6438115236514311270281194424142616034967697991530629947574767350105317227955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6438115236514311270281194424142616034967697991530629947574767350105317227955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6438115236514311270281194424142616034967697991530629947574767350105317227955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1307297401263664516870557130841388831325866294235886475931069917539874365216 : Int) * 6438115236514311270281194424142616034967697991530629947574767350105317227955 = (1307297401263664516870557130841388831325866294235886475931069917539874365216 : Int) * 6438115236514311270281194424142616034967697991530629947574767350105317227955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082F02LogY ^ 2) * q11EdgeS003G004082F02LogH3)) = q11EdgeS003G004082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F02LogY ^ 2) 2 3 q11EdgeS003G004082F02LogH3 q11EdgeS003G004082F02LogH2 q11EdgeS003G004082F02LogH3_exact hBridge32
theorem q11EdgeS003G004082F02LogH1_exact : hsum (q11EdgeS003G004082F02LogY ^ 2) 1 5 = q11EdgeS003G004082F02LogH1 := by
  have hBridge1 : q11EdgeS003G004082F02LogY = N3.frac (-278572338845) (1920450916707) := rfl
  have hInt2 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278572338845 : Int) * (-278572338845 : Int) * (3688131723480756651723849 : Int) = (77602547969573495934025 : Int) * 1920450916707 * 1920450916707 := rfl
  have hBridge6 : (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) = N3.frac (77602547969573495934025) (3688131723480756651723849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F02LogY ^ 2) = (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) := pow_two q11EdgeS003G004082F02LogY
  have hBridge8 : (q11EdgeS003G004082F02LogY ^ 2) = N3.frac (77602547969573495934025) (3688131723480756651723849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F02LogH1 = N3.frac (1603264391405962196922232473449366818868083690872752648511003633097372021881629201396821817367708133) (4748923408642649212787883352343737966617058835383735897941470323851174707932416499175126629768599759) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F02LogH2 = N3.frac (1307297401263664516870557130841388831325866294235886475931069917539874365216) (6438115236514311270281194424142616034967697991530629947574767350105317227955) := rfl
  have hInt19 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6438115236514311270281194424142616034967697991530629947574767350105317227955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4748923408642649212787883352343737966617058835383735897941470323851174707932416499175126629768599759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77602547969573495934025 : Int) * (1307297401263664516870557130841388831325866294235886475931069917539874365216 : Int) * (4748923408642649212787883352343737966617058835383735897941470323851174707932416499175126629768599759 : Int) = (20289921858412459326271356001454163329064079078174015863846858480313785904157035005112940778174880 : Int) * 3688131723480756651723849 * 6438115236514311270281194424142616034967697991530629947574767350105317227955 := rfl
  have hBridge23 : ((q11EdgeS003G004082F02LogY ^ 2) * q11EdgeS003G004082F02LogH2) = N3.frac (20289921858412459326271356001454163329064079078174015863846858480313785904157035005112940778174880) (4748923408642649212787883352343737966617058835383735897941470323851174707932416499175126629768599759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4748923408642649212787883352343737966617058835383735897941470323851174707932416499175126629768599759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4748923408642649212787883352343737966617058835383735897941470323851174707932416499175126629768599759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4748923408642649212787883352343737966617058835383735897941470323851174707932416499175126629768599759 + (20289921858412459326271356001454163329064079078174015863846858480313785904157035005112940778174880 : Int) * 3) * (4748923408642649212787883352343737966617058835383735897941470323851174707932416499175126629768599759 : Int) = (1603264391405962196922232473449366818868083690872752648511003633097372021881629201396821817367708133 : Int) * 3 * 4748923408642649212787883352343737966617058835383735897941470323851174707932416499175126629768599759 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082F02LogY ^ 2) * q11EdgeS003G004082F02LogH2)) = N3.frac (1603264391405962196922232473449366818868083690872752648511003633097372021881629201396821817367708133) (4748923408642649212787883352343737966617058835383735897941470323851174707932416499175126629768599759) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4748923408642649212787883352343737966617058835383735897941470323851174707932416499175126629768599759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4748923408642649212787883352343737966617058835383735897941470323851174707932416499175126629768599759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1603264391405962196922232473449366818868083690872752648511003633097372021881629201396821817367708133 : Int) * 4748923408642649212787883352343737966617058835383735897941470323851174707932416499175126629768599759 = (1603264391405962196922232473449366818868083690872752648511003633097372021881629201396821817367708133 : Int) * 4748923408642649212787883352343737966617058835383735897941470323851174707932416499175126629768599759 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082F02LogY ^ 2) * q11EdgeS003G004082F02LogH2)) = q11EdgeS003G004082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F02LogY ^ 2) 1 4 q11EdgeS003G004082F02LogH2 q11EdgeS003G004082F02LogH1 q11EdgeS003G004082F02LogH2_exact hBridge32
theorem q11EdgeS003G004082F02LogH0_exact : hsum (q11EdgeS003G004082F02LogY ^ 2) 0 6 = q11EdgeS003G004082F02LogH0 := by
  have hBridge1 : q11EdgeS003G004082F02LogY = N3.frac (-278572338845) (1920450916707) := rfl
  have hInt2 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278572338845 : Int) * (-278572338845 : Int) * (3688131723480756651723849 : Int) = (77602547969573495934025 : Int) * 1920450916707 * 1920450916707 := rfl
  have hBridge6 : (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) = N3.frac (77602547969573495934025) (3688131723480756651723849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F02LogY ^ 2) = (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) := pow_two q11EdgeS003G004082F02LogY
  have hBridge8 : (q11EdgeS003G004082F02LogY ^ 2) = N3.frac (77602547969573495934025) (3688131723480756651723849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F02LogH0 = N3.frac (17639072477637313688024914368689290323105151155640611581549369584264454582970377551619958441997665924863481641547226699877716) (17514655075795323449676017813532788558958614726099220632018663689755101884040416558107228507434398811997939917927618275952391) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F02LogH1 = N3.frac (1603264391405962196922232473449366818868083690872752648511003633097372021881629201396821817367708133) (4748923408642649212787883352343737966617058835383735897941470323851174707932416499175126629768599759) := rfl
  have hInt19 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4748923408642649212787883352343737966617058835383735897941470323851174707932416499175126629768599759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17514655075795323449676017813532788558958614726099220632018663689755101884040416558107228507434398811997939917927618275952391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77602547969573495934025 : Int) * (1603264391405962196922232473449366818868083690872752648511003633097372021881629201396821817367708133 : Int) * (17514655075795323449676017813532788558958614726099220632018663689755101884040416558107228507434398811997939917927618275952391 : Int) = (124417401841990238348896555156501764146536429541390949530705894509352698929960993512729934563267112865541723619608423925325 : Int) * 3688131723480756651723849 * 4748923408642649212787883352343737966617058835383735897941470323851174707932416499175126629768599759 := rfl
  have hBridge23 : ((q11EdgeS003G004082F02LogY ^ 2) * q11EdgeS003G004082F02LogH1) = N3.frac (124417401841990238348896555156501764146536429541390949530705894509352698929960993512729934563267112865541723619608423925325) (17514655075795323449676017813532788558958614726099220632018663689755101884040416558107228507434398811997939917927618275952391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17514655075795323449676017813532788558958614726099220632018663689755101884040416558107228507434398811997939917927618275952391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17514655075795323449676017813532788558958614726099220632018663689755101884040416558107228507434398811997939917927618275952391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17514655075795323449676017813532788558958614726099220632018663689755101884040416558107228507434398811997939917927618275952391 + (124417401841990238348896555156501764146536429541390949530705894509352698929960993512729934563267112865541723619608423925325 : Int) * 1) * (17514655075795323449676017813532788558958614726099220632018663689755101884040416558107228507434398811997939917927618275952391 : Int) = (17639072477637313688024914368689290323105151155640611581549369584264454582970377551619958441997665924863481641547226699877716 : Int) * 1 * 17514655075795323449676017813532788558958614726099220632018663689755101884040416558107228507434398811997939917927618275952391 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082F02LogY ^ 2) * q11EdgeS003G004082F02LogH1)) = N3.frac (17639072477637313688024914368689290323105151155640611581549369584264454582970377551619958441997665924863481641547226699877716) (17514655075795323449676017813532788558958614726099220632018663689755101884040416558107228507434398811997939917927618275952391) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17514655075795323449676017813532788558958614726099220632018663689755101884040416558107228507434398811997939917927618275952391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17514655075795323449676017813532788558958614726099220632018663689755101884040416558107228507434398811997939917927618275952391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17639072477637313688024914368689290323105151155640611581549369584264454582970377551619958441997665924863481641547226699877716 : Int) * 17514655075795323449676017813532788558958614726099220632018663689755101884040416558107228507434398811997939917927618275952391 = (17639072477637313688024914368689290323105151155640611581549369584264454582970377551619958441997665924863481641547226699877716 : Int) * 17514655075795323449676017813532788558958614726099220632018663689755101884040416558107228507434398811997939917927618275952391 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082F02LogY ^ 2) * q11EdgeS003G004082F02LogH1)) = q11EdgeS003G004082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F02LogY ^ 2) 0 5 q11EdgeS003G004082F02LogH1 q11EdgeS003G004082F02LogH0 q11EdgeS003G004082F02LogH1_exact hBridge32
theorem q11EdgeS003G004082F02LogP0_exact : (q11EdgeS003G004082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G004082F02LogP0 := by
  have hBridge1 : q11EdgeS003G004082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G004082F02LogP1_exact : (q11EdgeS003G004082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G004082F02LogP1 := by
  have hBridge1 : q11EdgeS003G004082F02LogP1 = N3.frac (77602547969573495934025) (3688131723480756651723849) := rfl
  have hBridge2 : q11EdgeS003G004082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082F02LogY = N3.frac (-278572338845) (1920450916707) := rfl
  have hInt4 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-278572338845 : Int) * (-278572338845 : Int) * (3688131723480756651723849 : Int) = (77602547969573495934025 : Int) * 1920450916707 * 1920450916707 := rfl
  have hBridge8 : (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) = N3.frac (77602547969573495934025) (3688131723480756651723849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F02LogY ^ 2) = (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) := pow_two q11EdgeS003G004082F02LogY
  have hBridge10 : (q11EdgeS003G004082F02LogY ^ 2) = N3.frac (77602547969573495934025) (3688131723480756651723849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (77602547969573495934025 : Int) * (3688131723480756651723849 : Int) = (77602547969573495934025 : Int) * 1 * 3688131723480756651723849 := rfl
  have hBridge15 : (q11EdgeS003G004082F02LogP0 * (q11EdgeS003G004082F02LogY ^ 2)) = N3.frac (77602547969573495934025) (3688131723480756651723849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77602547969573495934025 : Int) * 3688131723480756651723849 = (77602547969573495934025 : Int) * 3688131723480756651723849 := rfl
  have hBridge19 : (q11EdgeS003G004082F02LogP0 * (q11EdgeS003G004082F02LogY ^ 2)) = q11EdgeS003G004082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F02LogY ^ 2) 0 q11EdgeS003G004082F02LogP0 q11EdgeS003G004082F02LogP1 q11EdgeS003G004082F02LogP0_exact hBridge19
theorem q11EdgeS003G004082F02LogP2_exact : (q11EdgeS003G004082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G004082F02LogP2 := by
  have hBridge1 : q11EdgeS003G004082F02LogP2 = N3.frac (6022155451369955516421731941076793207152700625) (13602315609745136445763107223300380243663355374801) := rfl
  have hBridge2 : q11EdgeS003G004082F02LogP1 = N3.frac (77602547969573495934025) (3688131723480756651723849) := rfl
  have hBridge3 : q11EdgeS003G004082F02LogY = N3.frac (-278572338845) (1920450916707) := rfl
  have hInt4 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-278572338845 : Int) * (-278572338845 : Int) * (3688131723480756651723849 : Int) = (77602547969573495934025 : Int) * 1920450916707 * 1920450916707 := rfl
  have hBridge8 : (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) = N3.frac (77602547969573495934025) (3688131723480756651723849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F02LogY ^ 2) = (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) := pow_two q11EdgeS003G004082F02LogY
  have hBridge10 : (q11EdgeS003G004082F02LogY ^ 2) = N3.frac (77602547969573495934025) (3688131723480756651723849) := hBridge9.trans hBridge8
  have hInt11 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13602315609745136445763107223300380243663355374801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77602547969573495934025 : Int) * (77602547969573495934025 : Int) * (13602315609745136445763107223300380243663355374801 : Int) = (6022155451369955516421731941076793207152700625 : Int) * 3688131723480756651723849 * 3688131723480756651723849 := rfl
  have hBridge15 : (q11EdgeS003G004082F02LogP1 * (q11EdgeS003G004082F02LogY ^ 2)) = N3.frac (6022155451369955516421731941076793207152700625) (13602315609745136445763107223300380243663355374801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13602315609745136445763107223300380243663355374801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13602315609745136445763107223300380243663355374801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6022155451369955516421731941076793207152700625 : Int) * 13602315609745136445763107223300380243663355374801 = (6022155451369955516421731941076793207152700625 : Int) * 13602315609745136445763107223300380243663355374801 := rfl
  have hBridge19 : (q11EdgeS003G004082F02LogP1 * (q11EdgeS003G004082F02LogY ^ 2)) = q11EdgeS003G004082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F02LogY ^ 2) 1 q11EdgeS003G004082F02LogP1 q11EdgeS003G004082F02LogP2 q11EdgeS003G004082F02LogP1_exact hBridge19
theorem q11EdgeS003G004082F02LogP3_exact : (q11EdgeS003G004082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G004082F02LogP3 := by
  have hBridge1 : q11EdgeS003G004082F02LogP3 = N3.frac (467334607295165501393940778296184308756116815944046593980735576265625) (50167131713098529378814502006306098973774270063875038552530654676145329049) := rfl
  have hBridge2 : q11EdgeS003G004082F02LogP2 = N3.frac (6022155451369955516421731941076793207152700625) (13602315609745136445763107223300380243663355374801) := rfl
  have hBridge3 : q11EdgeS003G004082F02LogY = N3.frac (-278572338845) (1920450916707) := rfl
  have hInt4 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-278572338845 : Int) * (-278572338845 : Int) * (3688131723480756651723849 : Int) = (77602547969573495934025 : Int) * 1920450916707 * 1920450916707 := rfl
  have hBridge8 : (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) = N3.frac (77602547969573495934025) (3688131723480756651723849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F02LogY ^ 2) = (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) := pow_two q11EdgeS003G004082F02LogY
  have hBridge10 : (q11EdgeS003G004082F02LogY ^ 2) = N3.frac (77602547969573495934025) (3688131723480756651723849) := hBridge9.trans hBridge8
  have hInt11 : (13602315609745136445763107223300380243663355374801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50167131713098529378814502006306098973774270063875038552530654676145329049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6022155451369955516421731941076793207152700625 : Int) * (77602547969573495934025 : Int) * (50167131713098529378814502006306098973774270063875038552530654676145329049 : Int) = (467334607295165501393940778296184308756116815944046593980735576265625 : Int) * 13602315609745136445763107223300380243663355374801 * 3688131723480756651723849 := rfl
  have hBridge15 : (q11EdgeS003G004082F02LogP2 * (q11EdgeS003G004082F02LogY ^ 2)) = N3.frac (467334607295165501393940778296184308756116815944046593980735576265625) (50167131713098529378814502006306098973774270063875038552530654676145329049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50167131713098529378814502006306098973774270063875038552530654676145329049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50167131713098529378814502006306098973774270063875038552530654676145329049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (467334607295165501393940778296184308756116815944046593980735576265625 : Int) * 50167131713098529378814502006306098973774270063875038552530654676145329049 = (467334607295165501393940778296184308756116815944046593980735576265625 : Int) * 50167131713098529378814502006306098973774270063875038552530654676145329049 := rfl
  have hBridge19 : (q11EdgeS003G004082F02LogP2 * (q11EdgeS003G004082F02LogY ^ 2)) = q11EdgeS003G004082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F02LogY ^ 2) 2 q11EdgeS003G004082F02LogP2 q11EdgeS003G004082F02LogP3 q11EdgeS003G004082F02LogP2_exact hBridge19
theorem q11EdgeS003G004082F02LogP4_exact : (q11EdgeS003G004082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G004082F02LogP4 := by
  have hBridge1 : q11EdgeS003G004082F02LogP4 = N3.frac (36266356280464872660830173131763712416036167599709058028652939232611123840432626230875390625) (185022989947116203095631818922483297400664629950015684335381960669526287322042201266563375185789601) := rfl
  have hBridge2 : q11EdgeS003G004082F02LogP3 = N3.frac (467334607295165501393940778296184308756116815944046593980735576265625) (50167131713098529378814502006306098973774270063875038552530654676145329049) := rfl
  have hBridge3 : q11EdgeS003G004082F02LogY = N3.frac (-278572338845) (1920450916707) := rfl
  have hInt4 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-278572338845 : Int) * (-278572338845 : Int) * (3688131723480756651723849 : Int) = (77602547969573495934025 : Int) * 1920450916707 * 1920450916707 := rfl
  have hBridge8 : (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) = N3.frac (77602547969573495934025) (3688131723480756651723849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F02LogY ^ 2) = (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) := pow_two q11EdgeS003G004082F02LogY
  have hBridge10 : (q11EdgeS003G004082F02LogY ^ 2) = N3.frac (77602547969573495934025) (3688131723480756651723849) := hBridge9.trans hBridge8
  have hInt11 : (50167131713098529378814502006306098973774270063875038552530654676145329049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185022989947116203095631818922483297400664629950015684335381960669526287322042201266563375185789601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (467334607295165501393940778296184308756116815944046593980735576265625 : Int) * (77602547969573495934025 : Int) * (185022989947116203095631818922483297400664629950015684335381960669526287322042201266563375185789601 : Int) = (36266356280464872660830173131763712416036167599709058028652939232611123840432626230875390625 : Int) * 50167131713098529378814502006306098973774270063875038552530654676145329049 * 3688131723480756651723849 := rfl
  have hBridge15 : (q11EdgeS003G004082F02LogP3 * (q11EdgeS003G004082F02LogY ^ 2)) = N3.frac (36266356280464872660830173131763712416036167599709058028652939232611123840432626230875390625) (185022989947116203095631818922483297400664629950015684335381960669526287322042201266563375185789601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185022989947116203095631818922483297400664629950015684335381960669526287322042201266563375185789601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185022989947116203095631818922483297400664629950015684335381960669526287322042201266563375185789601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36266356280464872660830173131763712416036167599709058028652939232611123840432626230875390625 : Int) * 185022989947116203095631818922483297400664629950015684335381960669526287322042201266563375185789601 = (36266356280464872660830173131763712416036167599709058028652939232611123840432626230875390625 : Int) * 185022989947116203095631818922483297400664629950015684335381960669526287322042201266563375185789601 := rfl
  have hBridge19 : (q11EdgeS003G004082F02LogP3 * (q11EdgeS003G004082F02LogY ^ 2)) = q11EdgeS003G004082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F02LogY ^ 2) 3 q11EdgeS003G004082F02LogP3 q11EdgeS003G004082F02LogP4 q11EdgeS003G004082F02LogP3_exact hBridge19
theorem q11EdgeS003G004082F02LogP5_exact : (q11EdgeS003G004082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G004082F02LogP5 := by
  have hBridge1 : q11EdgeS003G004082F02LogP5 = N3.frac (2814361652936418306150298804828093937511070870642981917438120881803942029547940262000629023878534988064871103515625) (682389158797220394143221473254524229569816158159709894753973909990458514962613632134047863926015538129789866932244867894249) := rfl
  have hBridge2 : q11EdgeS003G004082F02LogP4 = N3.frac (36266356280464872660830173131763712416036167599709058028652939232611123840432626230875390625) (185022989947116203095631818922483297400664629950015684335381960669526287322042201266563375185789601) := rfl
  have hBridge3 : q11EdgeS003G004082F02LogY = N3.frac (-278572338845) (1920450916707) := rfl
  have hInt4 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-278572338845 : Int) * (-278572338845 : Int) * (3688131723480756651723849 : Int) = (77602547969573495934025 : Int) * 1920450916707 * 1920450916707 := rfl
  have hBridge8 : (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) = N3.frac (77602547969573495934025) (3688131723480756651723849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F02LogY ^ 2) = (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) := pow_two q11EdgeS003G004082F02LogY
  have hBridge10 : (q11EdgeS003G004082F02LogY ^ 2) = N3.frac (77602547969573495934025) (3688131723480756651723849) := hBridge9.trans hBridge8
  have hInt11 : (185022989947116203095631818922483297400664629950015684335381960669526287322042201266563375185789601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (682389158797220394143221473254524229569816158159709894753973909990458514962613632134047863926015538129789866932244867894249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36266356280464872660830173131763712416036167599709058028652939232611123840432626230875390625 : Int) * (77602547969573495934025 : Int) * (682389158797220394143221473254524229569816158159709894753973909990458514962613632134047863926015538129789866932244867894249 : Int) = (2814361652936418306150298804828093937511070870642981917438120881803942029547940262000629023878534988064871103515625 : Int) * 185022989947116203095631818922483297400664629950015684335381960669526287322042201266563375185789601 * 3688131723480756651723849 := rfl
  have hBridge15 : (q11EdgeS003G004082F02LogP4 * (q11EdgeS003G004082F02LogY ^ 2)) = N3.frac (2814361652936418306150298804828093937511070870642981917438120881803942029547940262000629023878534988064871103515625) (682389158797220394143221473254524229569816158159709894753973909990458514962613632134047863926015538129789866932244867894249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (682389158797220394143221473254524229569816158159709894753973909990458514962613632134047863926015538129789866932244867894249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (682389158797220394143221473254524229569816158159709894753973909990458514962613632134047863926015538129789866932244867894249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2814361652936418306150298804828093937511070870642981917438120881803942029547940262000629023878534988064871103515625 : Int) * 682389158797220394143221473254524229569816158159709894753973909990458514962613632134047863926015538129789866932244867894249 = (2814361652936418306150298804828093937511070870642981917438120881803942029547940262000629023878534988064871103515625 : Int) * 682389158797220394143221473254524229569816158159709894753973909990458514962613632134047863926015538129789866932244867894249 := rfl
  have hBridge19 : (q11EdgeS003G004082F02LogP4 * (q11EdgeS003G004082F02LogY ^ 2)) = q11EdgeS003G004082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F02LogY ^ 2) 4 q11EdgeS003G004082F02LogP4 q11EdgeS003G004082F02LogP5 q11EdgeS003G004082F02LogP4_exact hBridge19
theorem q11EdgeS003G004082F02LogP6_exact : (q11EdgeS003G004082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G004082F02LogP6 := by
  have hBridge1 : q11EdgeS003G004082F02LogP6 = N3.frac (218401635175726556274913204825779302599648694619883949693928740186463351171540257928212791882778611797935746745502159084317550820556640625) (2516741104319376187018184095928211219261881475586965459251552766151387489865243034046377040934808980308767453696983989904515898150842086780483244401) := rfl
  have hBridge2 : q11EdgeS003G004082F02LogP5 = N3.frac (2814361652936418306150298804828093937511070870642981917438120881803942029547940262000629023878534988064871103515625) (682389158797220394143221473254524229569816158159709894753973909990458514962613632134047863926015538129789866932244867894249) := rfl
  have hBridge3 : q11EdgeS003G004082F02LogY = N3.frac (-278572338845) (1920450916707) := rfl
  have hInt4 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-278572338845 : Int) * (-278572338845 : Int) * (3688131723480756651723849 : Int) = (77602547969573495934025 : Int) * 1920450916707 * 1920450916707 := rfl
  have hBridge8 : (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) = N3.frac (77602547969573495934025) (3688131723480756651723849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F02LogY ^ 2) = (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) := pow_two q11EdgeS003G004082F02LogY
  have hBridge10 : (q11EdgeS003G004082F02LogY ^ 2) = N3.frac (77602547969573495934025) (3688131723480756651723849) := hBridge9.trans hBridge8
  have hInt11 : (682389158797220394143221473254524229569816158159709894753973909990458514962613632134047863926015538129789866932244867894249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2516741104319376187018184095928211219261881475586965459251552766151387489865243034046377040934808980308767453696983989904515898150842086780483244401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2814361652936418306150298804828093937511070870642981917438120881803942029547940262000629023878534988064871103515625 : Int) * (77602547969573495934025 : Int) * (2516741104319376187018184095928211219261881475586965459251552766151387489865243034046377040934808980308767453696983989904515898150842086780483244401 : Int) = (218401635175726556274913204825779302599648694619883949693928740186463351171540257928212791882778611797935746745502159084317550820556640625 : Int) * 682389158797220394143221473254524229569816158159709894753973909990458514962613632134047863926015538129789866932244867894249 * 3688131723480756651723849 := rfl
  have hBridge15 : (q11EdgeS003G004082F02LogP5 * (q11EdgeS003G004082F02LogY ^ 2)) = N3.frac (218401635175726556274913204825779302599648694619883949693928740186463351171540257928212791882778611797935746745502159084317550820556640625) (2516741104319376187018184095928211219261881475586965459251552766151387489865243034046377040934808980308767453696983989904515898150842086780483244401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2516741104319376187018184095928211219261881475586965459251552766151387489865243034046377040934808980308767453696983989904515898150842086780483244401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2516741104319376187018184095928211219261881475586965459251552766151387489865243034046377040934808980308767453696983989904515898150842086780483244401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (218401635175726556274913204825779302599648694619883949693928740186463351171540257928212791882778611797935746745502159084317550820556640625 : Int) * 2516741104319376187018184095928211219261881475586965459251552766151387489865243034046377040934808980308767453696983989904515898150842086780483244401 = (218401635175726556274913204825779302599648694619883949693928740186463351171540257928212791882778611797935746745502159084317550820556640625 : Int) * 2516741104319376187018184095928211219261881475586965459251552766151387489865243034046377040934808980308767453696983989904515898150842086780483244401 := rfl
  have hBridge19 : (q11EdgeS003G004082F02LogP5 * (q11EdgeS003G004082F02LogY ^ 2)) = q11EdgeS003G004082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F02LogY ^ 2) 5 q11EdgeS003G004082F02LogP5 q11EdgeS003G004082F02LogP6 q11EdgeS003G004082F02LogP5_exact hBridge19
def q11EdgeS003G004082F02LogPositive : QI := ⟨((109042817613 : Rat) / 34359738368), ((3489370163675 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G004082F02LogPositive_exact : logPos q11EdgeS003G004082F02LogArgument q11EdgeS003G004082F02LogK = q11EdgeS003G004082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G004082F02LogArgument q11EdgeS003G004082F02LogK q11EdgeS003G004082F02LogDown q11EdgeS003G004082F02LogUp q11EdgeS003G004082F02LogY q11EdgeS003G004082F02LogH0 q11EdgeS003G004082F02LogP6 q11EdgeS003G004082F02LogPositive
    q11EdgeS003G004082F02LogDown_exact q11EdgeS003G004082F02LogUp_exact q11EdgeS003G004082F02LogY_exact q11EdgeS003G004082F02LogH0_exact q11EdgeS003G004082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F02LogDown = N3.frac (820939288931) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G004082F02LogUp = N3.frac (205234822233) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G004082F02LogY = N3.frac (-278572338845) (1920450916707) := rfl
  have hBridge7 : q11EdgeS003G004082F02LogH0 = N3.frac (17639072477637313688024914368689290323105151155640611581549369584264454582970377551619958441997665924863481641547226699877716) (17514655075795323449676017813532788558958614726099220632018663689755101884040416558107228507434398811997939917927618275952391) := rfl
  have hBridge8 : q11EdgeS003G004082F02LogP6 = N3.frac (218401635175726556274913204825779302599648694619883949693928740186463351171540257928212791882778611797935746745502159084317550820556640625) (2516741104319376187018184095928211219261881475586965459251552766151387489865243034046377040934808980308767453696983989904515898150842086780483244401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (820939288931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 820939288930 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G004082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1920450916707 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1920450916706 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-278572338845 : Int) * 1 < (0 : Int) * 1920450916707 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278572338844 rfl
  have hBridge16 : q11EdgeS003G004082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G004082F02LogY) = N3.frac (278572338845) (1920450916707) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-278572338845) (1920450916707))
  have hInt18 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17514655075795323449676017813532788558958614726099220632018663689755101884040416558107228507434398811997939917927618275952391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33636035396118039486033881992152305578254073168012077980998490598923320457535600792055168719905514563166875465579602861725936189438496437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-278572338845 : Int) * (17639072477637313688024914368689290323105151155640611581549369584264454582970377551619958441997665924863481641547226699877716 : Int) * (33636035396118039486033881992152305578254073168012077980998490598923320457535600792055168719905514563166875465579602861725936189438496437 : Int) = (-4913757675151895433716033064316622242410627700294059782538402333923854422176337181907456541768992070720180118215530866308366221616678020 : Int) * 1920450916707 * 17514655075795323449676017813532788558958614726099220632018663689755101884040416558107228507434398811997939917927618275952391 := rfl
  have hBridge22 : (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogH0) = N3.frac (-4913757675151895433716033064316622242410627700294059782538402333923854422176337181907456541768992070720180118215530866308366221616678020) (33636035396118039486033881992152305578254073168012077980998490598923320457535600792055168719905514563166875465579602861725936189438496437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33636035396118039486033881992152305578254073168012077980998490598923320457535600792055168719905514563166875465579602861725936189438496437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33636035396118039486033881992152305578254073168012077980998490598923320457535600792055168719905514563166875465579602861725936189438496437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4913757675151895433716033064316622242410627700294059782538402333923854422176337181907456541768992070720180118215530866308366221616678020 : Int) * (33636035396118039486033881992152305578254073168012077980998490598923320457535600792055168719905514563166875465579602861725936189438496437 : Int) = (-9827515350303790867432066128633244484821255400588119565076804667847708844352674363814913083537984141440360236431061732616732443233356040 : Int) * 1 * 33636035396118039486033881992152305578254073168012077980998490598923320457535600792055168719905514563166875465579602861725936189438496437 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogH0)) = N3.frac (-9827515350303790867432066128633244484821255400588119565076804667847708844352674363814913083537984141440360236431061732616732443233356040) (33636035396118039486033881992152305578254073168012077980998490598923320457535600792055168719905514563166875465579602861725936189438496437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2516741104319376187018184095928211219261881475586965459251552766151387489865243034046377040934808980308767453696983989904515898150842086780483244401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4833277760904333515661457919903821262094202455692569657119989763868613705251677656631710799815411970459908368361659079613229990002840131721575892986353975107507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (278572338845 : Int) * (218401635175726556274913204825779302599648694619883949693928740186463351171540257928212791882778611797935746745502159084317550820556640625 : Int) * (4833277760904333515661457919903821262094202455692569657119989763868613705251677656631710799815411970459908368361659079613229990002840131721575892986353975107507 : Int) = (60840654318474569353680082267691881074977125535612240108714051050507437144732540452136791545632868965893271513926133440115603692764612283702392578125 : Int) * 1920450916707 * 2516741104319376187018184095928211219261881475586965459251552766151387489865243034046377040934808980308767453696983989904515898150842086780483244401 := rfl
  have hBridge32 : ((-q11EdgeS003G004082F02LogY) * q11EdgeS003G004082F02LogP6) = N3.frac (60840654318474569353680082267691881074977125535612240108714051050507437144732540452136791545632868965893271513926133440115603692764612283702392578125) (4833277760904333515661457919903821262094202455692569657119989763868613705251677656631710799815411970459908368361659079613229990002840131721575892986353975107507) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1920450916707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-278572338845 : Int) * (-278572338845 : Int) * (3688131723480756651723849 : Int) = (77602547969573495934025 : Int) * 1920450916707 * 1920450916707 := rfl
  have hBridge37 : (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) = N3.frac (77602547969573495934025) (3688131723480756651723849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G004082F02LogY ^ 2) = (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogY) := pow_two q11EdgeS003G004082F02LogY
  have hBridge39 : (q11EdgeS003G004082F02LogY ^ 2) = N3.frac (77602547969573495934025) (3688131723480756651723849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3688131723480756651723849 - (77602547969573495934025 : Int) * 1) * (3688131723480756651723849 : Int) = (3610529175511183155789824 : Int) * 1 * 3688131723480756651723849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G004082F02LogY ^ 2)) = N3.frac (3610529175511183155789824) (3688131723480756651723849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4833277760904333515661457919903821262094202455692569657119989763868613705251677656631710799815411970459908368361659079613229990002840131721575892986353975107507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3688131723480756651723849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4731580018683546936240513435146568817654476715023818314964974680181585015077905830684340238994368390155227717301127574422108039287768388749132087805545054994432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3610529175511183155789824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (60840654318474569353680082267691881074977125535612240108714051050507437144732540452136791545632868965893271513926133440115603692764612283702392578125 : Int) * 3688131723480756651723849 * (4731580018683546936240513435146568817654476715023818314964974680181585015077905830684340238994368390155227717301127574422108039287768388749132087805545054994432 : Int) = (60840654318474569353680082267691881074977125535612240108714051050507437144732540452136791545632868965893271513926133440115603692764612283702392578125 : Int) * 4833277760904333515661457919903821262094202455692569657119989763868613705251677656631710799815411970459908368361659079613229990002840131721575892986353975107507 * (3610529175511183155789824 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G004082F02LogY) * q11EdgeS003G004082F02LogP6) / ((1 : Rat) - (q11EdgeS003G004082F02LogY ^ 2))) = N3.frac (60840654318474569353680082267691881074977125535612240108714051050507437144732540452136791545632868965893271513926133440115603692764612283702392578125) (4731580018683546936240513435146568817654476715023818314964974680181585015077905830684340238994368390155227717301127574422108039287768388749132087805545054994432) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4731580018683546936240513435146568817654476715023818314964974680181585015077905830684340238994368390155227717301127574422108039287768388749132087805545054994432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2365790009341773468120256717573284408827238357511909157482487340090792507538952915342170119497184195077613858650563787211054019643884194374566043902772527497216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (60840654318474569353680082267691881074977125535612240108714051050507437144732540452136791545632868965893271513926133440115603692764612283702392578125 : Int) * (2365790009341773468120256717573284408827238357511909157482487340090792507538952915342170119497184195077613858650563787211054019643884194374566043902772527497216 : Int) = (60840654318474569353680082267691881074977125535612240108714051050507437144732540452136791545632868965893271513926133440115603692764612283702392578125 : Int) * 1 * 4731580018683546936240513435146568817654476715023818314964974680181585015077905830684340238994368390155227717301127574422108039287768388749132087805545054994432 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G004082F02LogY) * q11EdgeS003G004082F02LogP6) / ((1 : Rat) - (q11EdgeS003G004082F02LogY ^ 2)))) = N3.frac (60840654318474569353680082267691881074977125535612240108714051050507437144732540452136791545632868965893271513926133440115603692764612283702392578125) (2365790009341773468120256717573284408827238357511909157482487340090792507538952915342170119497184195077613858650563787211054019643884194374566043902772527497216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G004082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G004082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G004082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G004082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((205234822233 : Int) * 1099511627776 - (820939288931 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G004082F02LogUp - q11EdgeS003G004082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (820939288931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (820939288931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (820939288931 : Int) = (1 : Int) * 1099511627776 * (820939288931 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G004082F02LogUp - q11EdgeS003G004082F02LogDown) / q11EdgeS003G004082F02LogDown) = N3.frac (1) (820939288931) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (33636035396118039486033881992152305578254073168012077980998490598923320457535600792055168719905514563166875465579602861725936189438496437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2365790009341773468120256717573284408827238357511909157482487340090792507538952915342170119497184195077613858650563787211054019643884194374566043902772527497216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (182165830719316557045259767253142899479697353528417005126151525186991023080499374481347099201283183020976267116093411615251159512579082966841585380513484617285632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9827515350303790867432066128633244484821255400588119565076804667847708844352674363814913083537984141440360236431061732616732443233356040 : Int) * 2365790009341773468120256717573284408827238357511909157482487340090792507538952915342170119497184195077613858650563787211054019643884194374566043902772527497216 - (60840654318474569353680082267691881074977125535612240108714051050507437144732540452136791545632868965893271513926133440115603692764612283702392578125 : Int) * 33636035396118039486033881992152305578254073168012077980998490598923320457535600792055168719905514563166875465579602861725936189438496437) * (182165830719316557045259767253142899479697353528417005126151525186991023080499374481347099201283183020976267116093411615251159512579082966841585380513484617285632 : Int) = (-53223796347268493907977434234341491910467818696126169396458644602392437452244881384720496803515986568279564455170782864117005383870068354754320786359856829921065 : Int) * 33636035396118039486033881992152305578254073168012077980998490598923320457535600792055168719905514563166875465579602861725936189438496437 * 2365790009341773468120256717573284408827238357511909157482487340090792507538952915342170119497184195077613858650563787211054019643884194374566043902772527497216 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082F02LogY) * q11EdgeS003G004082F02LogP6) / ((1 : Rat) - (q11EdgeS003G004082F02LogY ^ 2))))) = N3.frac (-53223796347268493907977434234341491910467818696126169396458644602392437452244881384720496803515986568279564455170782864117005383870068354754320786359856829921065) (182165830719316557045259767253142899479697353528417005126151525186991023080499374481347099201283183020976267116093411615251159512579082966841585380513484617285632) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G004082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (182165830719316557045259767253142899479697353528417005126151525186991023080499374481347099201283183020976267116093411615251159512579082966841585380513484617285632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17372687408382087425733544087709703395814643242685032379737045782755949314165055702337942047241514494035364829644528543019405318506153389629515207339619123200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-53223796347268493907977434234341491910467818696126169396458644602392437452244881384720496803515986568279564455170782864117005383870068354754320786359856829921065 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 182165830719316557045259767253142899479697353528417005126151525186991023080499374481347099201283183020976267116093411615251159512579082966841585380513484617285632) * (17372687408382087425733544087709703395814643242685032379737045782755949314165055702337942047241514494035364829644528543019405318506153389629515207339619123200000000000000000000 : Int) = (55133329719543860773548129275123195732586206973712790498223896814895011774239652318276031396236109130857264035955391405392528895510341875047937284236146605289053393213573950247 : Int) * 182165830719316557045259767253142899479697353528417005126151525186991023080499374481347099201283183020976267116093411615251159512579082966841585380513484617285632 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082F02LogY) * q11EdgeS003G004082F02LogP6) / ((1 : Rat) - (q11EdgeS003G004082F02LogY ^ 2))))) + ((q11EdgeS003G004082F02LogK : Rat) * L2.lo)) = N3.frac (55133329719543860773548129275123195732586206973712790498223896814895011774239652318276031396236109130857264035955391405392528895510341875047937284236146605289053393213573950247) (17372687408382087425733544087709703395814643242685032379737045782755949314165055702337942047241514494035364829644528543019405318506153389629515207339619123200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (33636035396118039486033881992152305578254073168012077980998490598923320457535600792055168719905514563166875465579602861725936189438496437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2365790009341773468120256717573284408827238357511909157482487340090792507538952915342170119497184195077613858650563787211054019643884194374566043902772527497216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (182165830719316557045259767253142899479697353528417005126151525186991023080499374481347099201283183020976267116093411615251159512579082966841585380513484617285632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9827515350303790867432066128633244484821255400588119565076804667847708844352674363814913083537984141440360236431061732616732443233356040 : Int) * 2365790009341773468120256717573284408827238357511909157482487340090792507538952915342170119497184195077613858650563787211054019643884194374566043902772527497216 + (60840654318474569353680082267691881074977125535612240108714051050507437144732540452136791545632868965893271513926133440115603692764612283702392578125 : Int) * 33636035396118039486033881992152305578254073168012077980998490598923320457535600792055168719905514563166875465579602861725936189438496437) * (182165830719316557045259767253142899479697353528417005126151525186991023080499374481347099201283183020976267116093411615251159512579082966841585380513484617285632 : Int) = (-53223796337899033142932350553874759241243269010579692063974359625650473590466736064431685573886920670252102634423219050972380834092265386068570494669688372889815 : Int) * 33636035396118039486033881992152305578254073168012077980998490598923320457535600792055168719905514563166875465579602861725936189438496437 * 2365790009341773468120256717573284408827238357511909157482487340090792507538952915342170119497184195077613858650563787211054019643884194374566043902772527497216 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082F02LogY) * q11EdgeS003G004082F02LogP6) / ((1 : Rat) - (q11EdgeS003G004082F02LogY ^ 2))))) = N3.frac (-53223796337899033142932350553874759241243269010579692063974359625650473590466736064431685573886920670252102634423219050972380834092265386068570494669688372889815) (182165830719316557045259767253142899479697353528417005126151525186991023080499374481347099201283183020976267116093411615251159512579082966841585380513484617285632) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (182165830719316557045259767253142899479697353528417005126151525186991023080499374481347099201283183020976267116093411615251159512579082966841585380513484617285632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (820939288931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (182165830719316557045259767253142899479697353528417005126151525186991023080499374481347099201283183020976267116093411615251159512579082966841585380513484617285632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-53223796337899033142932350553874759241243269010579692063974359625650473590466736064431685573886920670252102634423219050972380834092265386068570494669688372889815 : Int) * 820939288931 + (1 : Int) * 182165830719316557045259767253142899479697353528417005126151525186991023080499374481347099201283183020976267116093411615251159512579082966841585380513484617285632) * (182165830719316557045259767253142899479697353528417005126151525186991023080499374481347099201283183020976267116093411615251159512579082966841585380513484617285632 : Int) = (-53223796337677133870750449162594397505198390959595347058351980635680978202489408785056054476812864509566396851241620142072280992081465914377888327168385295485143 : Int) * 182165830719316557045259767253142899479697353528417005126151525186991023080499374481347099201283183020976267116093411615251159512579082966841585380513484617285632 * 820939288931 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082F02LogY) * q11EdgeS003G004082F02LogP6) / ((1 : Rat) - (q11EdgeS003G004082F02LogY ^ 2))))) + ((q11EdgeS003G004082F02LogUp - q11EdgeS003G004082F02LogDown) / q11EdgeS003G004082F02LogDown)) = N3.frac (-53223796337677133870750449162594397505198390959595347058351980635680978202489408785056054476812864509566396851241620142072280992081465914377888327168385295485143) (182165830719316557045259767253142899479697353528417005126151525186991023080499374481347099201283183020976267116093411615251159512579082966841585380513484617285632) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G004082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (182165830719316557045259767253142899479697353528417005126151525186991023080499374481347099201283183020976267116093411615251159512579082966841585380513484617285632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17372687408382087425733544087709703395814643242685032379737045782755949314165055702337942047241514494035364829644528543019405318506153389629515207339619123200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-53223796337677133870750449162594397505198390959595347058351980635680978202489408785056054476812864509566396851241620142072280992081465914377888327168385295485143 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 182165830719316557045259767253142899479697353528417005126151525186991023080499374481347099201283183020976267116093411615251159512579082966841585380513484617285632) * (17372687408382087425733544087709703395814643242685032379737045782755949314165055702337942047241514494035364829644528543019405318506153389629515207339619123200000000000000000000 : Int) = (55133329720458564146325859666181514556447875233600155537620674037943559926723232929085300103712307225332047275313871728912198020816382591071638785772932393755519336254666577113 : Int) * 182165830719316557045259767253142899479697353528417005126151525186991023080499374481347099201283183020976267116093411615251159512579082966841585380513484617285632 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082F02LogY) * q11EdgeS003G004082F02LogP6) / ((1 : Rat) - (q11EdgeS003G004082F02LogY ^ 2))))) + ((q11EdgeS003G004082F02LogUp - q11EdgeS003G004082F02LogDown) / q11EdgeS003G004082F02LogDown)) + ((q11EdgeS003G004082F02LogK : Rat) * L2.hi)) = N3.frac (55133329720458564146325859666181514556447875233600155537620674037943559926723232929085300103712307225332047275313871728912198020816382591071638785772932393755519336254666577113) (17372687408382087425733544087709703395814643242685032379737045782755949314165055702337942047241514494035364829644528543019405318506153389629515207339619123200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17372687408382087425733544087709703395814643242685032379737045782755949314165055702337942047241514494035364829644528543019405318506153389629515207339619123200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3489370163616 : Int) * 17372687408382087425733544087709703395814643242685032379737045782755949314165055702337942047241514494035364829644528543019405318506153389629515207339619123200000000000000000000 ≤ (55133329719543860773548129275123195732586206973712790498223896814895011774239652318276031396236109130857264035955391405392528895510341875047937284236146605289053393213573950247 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10760508775945160219226689906344734576052892976109537815466508671402542695272679452996958577830538780155266191535319232854367401879044764239394759637205875232885654629407260672 rfl
  have hInt115 : (55133329719543860773548129275123195732586206973712790498223896814895011774239652318276031396236109130857264035955391405392528895510341875047937284236146605289053393213573950247 : Int) * 1099511627776 < ((3489370163616 : Int)+1) * 17372687408382087425733544087709703395814643242685032379737045782755949314165055702337942047241514494035364829644528543019405318506153389629515207339619123200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6612178632436927206506854181364968819761750266575494564270537111353406618892376249340983469410975713880098638109209310165037916627108625390120447702413247967114345370592739327 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082F02LogY) * q11EdgeS003G004082F02LogP6) / ((1 : Rat) - (q11EdgeS003G004082F02LogY ^ 2))))) + ((q11EdgeS003G004082F02LogK : Rat) * L2.lo))) = N3.frac (3489370163616) 1099511627776 := root129_rdn_cert (3489370163616 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17372687408382087425733544087709703395814643242685032379737045782755949314165055702337942047241514494035364829644528543019405318506153389629515207339619123200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3489370163675 : Int)-1) * 17372687408382087425733544087709703395814643242685032379737045782755949314165055702337942047241514494035364829644528543019405318506153389629515207339619123200000000000000000000 < (55133329720458564146325859666181514556447875233600155537620674037943559926723232929085300103712307225332047275313871728912198020816382591071638785772932393755519336254666577113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8871633424823758442078298189306636298473725783042553433268057482296656977510825942730467469621049417909036574931161255903800769474752317174220553726872552811539477656856690687 rfl
  have hInt119 : (55133329720458564146325859666181514556447875233600155537620674037943559926723232929085300103712307225332047275313871728912198020816382591071638785772932393755519336254666577113 : Int) * 1099511627776 ≤ (3489370163675 : Int) * 17372687408382087425733544087709703395814643242685032379737045782755949314165055702337942047241514494035364829644528543019405318506153389629515207339619123200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8501053983558328983655245898403067097340917459642478946468988300459292336654229759607474577620465076126328254713367287115604549031401072455294653612746570388460522343143309312 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082F02LogY) * q11EdgeS003G004082F02LogP6) / ((1 : Rat) - (q11EdgeS003G004082F02LogY ^ 2))))) + ((q11EdgeS003G004082F02LogUp - q11EdgeS003G004082F02LogDown) / q11EdgeS003G004082F02LogDown)) + ((q11EdgeS003G004082F02LogK : Rat) * L2.hi))) = N3.frac (3489370163675) 1099511627776 := root129_rup_cert (3489370163675 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G004082F02LogPositive.lo = N3.frac (109042817613) (34359738368) := rfl
  have hBridge122 : q11EdgeS003G004082F02LogPositive.hi = N3.frac (3489370163675) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3489370163616 : Int) * 34359738368 = (109042817613 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082F02LogY) * q11EdgeS003G004082F02LogP6) / ((1 : Rat) - (q11EdgeS003G004082F02LogY ^ 2))))) + ((q11EdgeS003G004082F02LogK : Rat) * L2.lo))) = q11EdgeS003G004082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3489370163675 : Int) * 1099511627776 = (3489370163675 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G004082F02LogY * q11EdgeS003G004082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082F02LogY) * q11EdgeS003G004082F02LogP6) / ((1 : Rat) - (q11EdgeS003G004082F02LogY ^ 2))))) + ((q11EdgeS003G004082F02LogUp - q11EdgeS003G004082F02LogDown) / q11EdgeS003G004082F02LogDown)) + ((q11EdgeS003G004082F02LogK : Rat) * L2.hi))) = q11EdgeS003G004082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G004082F02LogValue : QI := ⟨((109042817613 : Rat) / 34359738368), ((3489370163675 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G004082F02LogValue_exact : logI q11EdgeS003G004082F02LogArgument = q11EdgeS003G004082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G004082F02LogArgument q11EdgeS003G004082F02LogK q11EdgeS003G004082F02LogPositive q11EdgeS003G004082F02LogValue q11EdgeS003G004082F02LogK_exact q11EdgeS003G004082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F02LogArgument = N3.frac (38020114853164764898448385646147555917525481) (1591300619533030512853638941169162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1591300619533030512853638941169162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1591300619533030512853638941169162024999999 rfl
  have hInt7 : (0 : Int) * 1591300619533030512853638941169162025000000 < (38020114853164764898448385646147555917525481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38020114853164764898448385646147555917525480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G004082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082F02LogPositive.lo = N3.frac (109042817613) (34359738368) := rfl
  have hBridge10 : q11EdgeS003G004082F02LogPositive.hi = N3.frac (3489370163675) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G004082F02LogValue.lo = N3.frac (109042817613) (34359738368) := rfl
  have hBridge12 : q11EdgeS003G004082F02LogValue.hi = N3.frac (3489370163675) (1099511627776) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (109042817613 : Int) * 34359738368 = (109042817613 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS003G004082F02LogPositive.lo = q11EdgeS003G004082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3489370163675 : Int) * 1099511627776 = (3489370163675 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G004082F02LogPositive.hi = q11EdgeS003G004082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G004082F02AtanMagnitude : Rat := ((6159946672361809520941 : Rat) / 274174847175000000000)
def q11EdgeS003G004082F02AtanReduced : Rat := ((274174847175000000000 : Rat) / 6159946672361809520941)
def q11EdgeS003G004082F02AtanRatio : Rat := ((274174847175000000000 : Rat) / 6159946672361809520941)
def q11EdgeS003G004082F02AtanDown : Rat := ((24469240445 : Rat) / 549755813888)
def q11EdgeS003G004082F02AtanUp : Rat := ((48938480891 : Rat) / 1099511627776)
def q11EdgeS003G004082F02AtanIndex : Nat := 0
theorem q11EdgeS003G004082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G004082F02AtanArgument = q11EdgeS003G004082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G004082F02AtanArgument = N3.frac (6159946672361809520941) (274174847175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt5 : (0 : Int) * 274174847175000000000 ≤ (6159946672361809520941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6159946672361809520941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G004082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G004082F02AtanMagnitude = N3.frac (6159946672361809520941) (274174847175000000000) := rfl
  have hInt8 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6159946672361809520941 : Int) * 274174847175000000000 = (6159946672361809520941 : Int) * 274174847175000000000 := rfl
  have hBridge11 : q11EdgeS003G004082F02AtanArgument = q11EdgeS003G004082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G004082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G004082F02AtanMagnitude = q11EdgeS003G004082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G004082F02AtanMagnitude = N3.frac (6159946672361809520941) (274174847175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt5 : (1 : Int) * 274174847175000000000 < (6159946672361809520941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5885771825186809520940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G004082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6159946672361809520941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6159946672361809520941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 274174847175000000000 * (6159946672361809520941 : Int) = (274174847175000000000 : Int) * 1 * (6159946672361809520941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G004082F02AtanMagnitude) = N3.frac (274174847175000000000) (6159946672361809520941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G004082F02AtanReduced = N3.frac (274174847175000000000) (6159946672361809520941) := rfl
  have hInt14 : (6159946672361809520941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6159946672361809520941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (274174847175000000000 : Int) * 6159946672361809520941 = (274174847175000000000 : Int) * 6159946672361809520941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G004082F02AtanMagnitude) = q11EdgeS003G004082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G004082F02AtanIndex_exact : atIdx q11EdgeS003G004082F02AtanReduced = q11EdgeS003G004082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G004082F02AtanReduced = N3.frac (274174847175000000000) (6159946672361809520941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6159946672361809520941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6159946672361809520940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (274174847175000000000 : Int) * 8 < (1 : Int) * 6159946672361809520941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3966547894961809520940 rfl
  have hBridge13 : q11EdgeS003G004082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G004082F02AtanIndex]
theorem q11EdgeS003G004082F02AtanRatio_exact : (q11EdgeS003G004082F02AtanReduced - (q11EdgeS003G004082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G004082F02AtanReduced * ((q11EdgeS003G004082F02AtanIndex : Rat) / 4)) = q11EdgeS003G004082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G004082F02AtanReduced = N3.frac (274174847175000000000) (6159946672361809520941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G004082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G004082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G004082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G004082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6159946672361809520941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6159946672361809520941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((274174847175000000000 : Int) * 1 - (0 : Int) * 6159946672361809520941) * (6159946672361809520941 : Int) = (274174847175000000000 : Int) * 6159946672361809520941 * 1 := rfl
  have hBridge16 : (q11EdgeS003G004082F02AtanReduced - ((q11EdgeS003G004082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (274174847175000000000) (6159946672361809520941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6159946672361809520941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (274174847175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6159946672361809520941 * 1 := rfl
  have hBridge22 : (q11EdgeS003G004082F02AtanReduced * ((q11EdgeS003G004082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G004082F02AtanReduced * ((q11EdgeS003G004082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6159946672361809520941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6159946672361809520941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274174847175000000000 : Int) * 1 * (6159946672361809520941 : Int) = (274174847175000000000 : Int) * 6159946672361809520941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082F02AtanReduced - ((q11EdgeS003G004082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082F02AtanReduced * ((q11EdgeS003G004082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (274174847175000000000) (6159946672361809520941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G004082F02AtanRatio = N3.frac (274174847175000000000) (6159946672361809520941) := rfl
  have hInt35 : (6159946672361809520941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6159946672361809520941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (274174847175000000000 : Int) * 6159946672361809520941 = (274174847175000000000 : Int) * 6159946672361809520941 := rfl
  have hBridge38 : ((q11EdgeS003G004082F02AtanReduced - ((q11EdgeS003G004082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082F02AtanReduced * ((q11EdgeS003G004082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G004082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G004082F02AtanDown_exact : rdn q11EdgeS003G004082F02AtanRatio = q11EdgeS003G004082F02AtanDown := by
  have hBridge1 : q11EdgeS003G004082F02AtanRatio = N3.frac (274174847175000000000) (6159946672361809520941) := rfl
  have hInt2 : 0 < (6159946672361809520941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (48938480890 : Int) * 6159946672361809520941 ≤ (274174847175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3822778726408816682510 rfl
  have hInt4 : (274174847175000000000 : Int) * 1099511627776 < ((48938480890 : Int)+1) * 6159946672361809520941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2337167945952992838430 rfl
  have hBridge5 : (rdn q11EdgeS003G004082F02AtanRatio) = N3.frac (48938480890) 1099511627776 := root129_rdn_cert (48938480890 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082F02AtanDown = N3.frac (24469240445) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48938480890 : Int) * 549755813888 = (24469240445 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G004082F02AtanRatio) = q11EdgeS003G004082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G004082F02AtanUp_exact : rup q11EdgeS003G004082F02AtanRatio = q11EdgeS003G004082F02AtanUp := by
  have hBridge1 : q11EdgeS003G004082F02AtanRatio = N3.frac (274174847175000000000) (6159946672361809520941) := rfl
  have hInt2 : 0 < (6159946672361809520941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((48938480891 : Int)-1) * 6159946672361809520941 < (274174847175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3822778726408816682509 rfl
  have hInt4 : (274174847175000000000 : Int) * 1099511627776 ≤ (48938480891 : Int) * 6159946672361809520941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2337167945952992838431 rfl
  have hBridge5 : (rup q11EdgeS003G004082F02AtanRatio) = N3.frac (48938480891) 1099511627776 := root129_rup_cert (48938480891 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082F02AtanUp = N3.frac (48938480891) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48938480891 : Int) * 1099511627776 = (48938480891 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G004082F02AtanRatio) = q11EdgeS003G004082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G004082F02AtanH0 : Rat := ((1746405133201039719535312399325318689015491773571712210290800583336343553669651332797305368039026456784473839614465540457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS003G004082F02AtanH1 : Rat := ((1925106798838018823532133972353188777041632741224138078398293708901028727599592588521354017925791 : Rat) / (693 * 2 ^ 312))
def q11EdgeS003G004082F02AtanH2 : Rat := ((19104610198196264078247776346265340728182279245522853691001781062261808637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G004082F02AtanH3 : Rat := ((9029130108633118337527021228638158405882424377839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G004082F02AtanH4 : Rat := ((3319157310388633216259759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G004082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082F02AtanP1 : Rat := ((598743727955223798025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G004082F02AtanP2 : Rat := ((358494051765719043809619982663305993900625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G004082F02AtanP3 : Rat := ((214646065003979600822469249396399781801077286425877496921265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G004082F02AtanP4 : Rat := ((128517985151402045472639934763755395904763725422982722328357086121995969702375390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G004082F02AtanP5 : Rat := ((76949337538844557872554727599616644968701430402397263612276445177991070542454330808739208872105478515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G004082F02AtanP6 : Rat := ((46072933221692636313643413155587874587171195930373434951043999952767388928475345298814360971349537504110111900480351806640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G004082F02AtanH6_exact : hsum (-q11EdgeS003G004082F02AtanDown ^ 2) 6 0 = q11EdgeS003G004082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G004082F02AtanDown = N3.frac (24469240445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24469240445 : Int) * (24469240445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (598743727955223798025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F02AtanDown ^ 2) = (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) := pow_two q11EdgeS003G004082F02AtanDown
  have hBridge8 : (q11EdgeS003G004082F02AtanDown ^ 2) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F02AtanDown ^ 2)) = N3.frac (-598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G004082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G004082F02AtanH5_exact : hsum (-q11EdgeS003G004082F02AtanDown ^ 2) 5 1 = q11EdgeS003G004082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G004082F02AtanDown = N3.frac (24469240445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24469240445 : Int) * (24469240445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (598743727955223798025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F02AtanDown ^ 2) = (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) := pow_two q11EdgeS003G004082F02AtanDown
  have hBridge8 : (q11EdgeS003G004082F02AtanDown ^ 2) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F02AtanDown ^ 2)) = N3.frac (-598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-598743727955223798025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F02AtanDown ^ 2)) * q11EdgeS003G004082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082F02AtanDown ^ 2)) * q11EdgeS003G004082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082F02AtanDown ^ 2)) * q11EdgeS003G004082F02AtanH6)) = q11EdgeS003G004082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F02AtanDown ^ 2) 5 0 q11EdgeS003G004082F02AtanH6 q11EdgeS003G004082F02AtanH5 q11EdgeS003G004082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_38890fac18502366 : q11EdgeS003G004082F02AtanH4 = N3.frac (3319157310388633216259759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G004082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F02AtanH4_exact : hsum (-q11EdgeS003G004082F02AtanDown ^ 2) 4 2 = q11EdgeS003G004082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G004082F02AtanDown = N3.frac (24469240445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24469240445 : Int) * (24469240445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (598743727955223798025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F02AtanDown ^ 2) = (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) := pow_two q11EdgeS003G004082F02AtanDown
  have hBridge8 : (q11EdgeS003G004082F02AtanDown ^ 2) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F02AtanDown ^ 2)) = N3.frac (-598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F02AtanH4 = N3.frac (3319157310388633216259759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_38890fac18502366
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-598743727955223798025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-598743727955223798025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F02AtanDown ^ 2)) * q11EdgeS003G004082F02AtanH5) = N3.frac (-598743727955223798025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-598743727955223798025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3319157310388633216259759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082F02AtanDown ^ 2)) * q11EdgeS003G004082F02AtanH5)) = N3.frac (3319157310388633216259759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3319157310388633216259759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3319157310388633216259759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082F02AtanDown ^ 2)) * q11EdgeS003G004082F02AtanH5)) = q11EdgeS003G004082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F02AtanDown ^ 2) 4 1 q11EdgeS003G004082F02AtanH5 q11EdgeS003G004082F02AtanH4 q11EdgeS003G004082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_084845788476ebb9 : q11EdgeS003G004082F02AtanH3 = N3.frac (9029130108633118337527021228638158405882424377839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G004082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F02AtanH3_exact : hsum (-q11EdgeS003G004082F02AtanDown ^ 2) 3 3 = q11EdgeS003G004082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G004082F02AtanDown = N3.frac (24469240445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24469240445 : Int) * (24469240445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (598743727955223798025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F02AtanDown ^ 2) = (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) := pow_two q11EdgeS003G004082F02AtanDown
  have hBridge8 : (q11EdgeS003G004082F02AtanDown ^ 2) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F02AtanDown ^ 2)) = N3.frac (-598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F02AtanH3 = N3.frac (9029130108633118337527021228638158405882424377839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_084845788476ebb9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F02AtanH4 = N3.frac (3319157310388633216259759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_38890fac18502366
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-598743727955223798025 : Int) * (3319157310388633216259759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1987324621691924122611239113406111176951175975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F02AtanDown ^ 2)) * q11EdgeS003G004082F02AtanH4) = N3.frac (-1987324621691924122611239113406111176951175975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1987324621691924122611239113406111176951175975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9029130108633118337527021228638158405882424377839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082F02AtanDown ^ 2)) * q11EdgeS003G004082F02AtanH4)) = N3.frac (9029130108633118337527021228638158405882424377839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9029130108633118337527021228638158405882424377839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9029130108633118337527021228638158405882424377839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082F02AtanDown ^ 2)) * q11EdgeS003G004082F02AtanH4)) = q11EdgeS003G004082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F02AtanDown ^ 2) 3 2 q11EdgeS003G004082F02AtanH4 q11EdgeS003G004082F02AtanH3 q11EdgeS003G004082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_67e460857ac2fdba : q11EdgeS003G004082F02AtanH2 = N3.frac (19104610198196264078247776346265340728182279245522853691001781062261808637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G004082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F02AtanH2_exact : hsum (-q11EdgeS003G004082F02AtanDown ^ 2) 2 4 = q11EdgeS003G004082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G004082F02AtanDown = N3.frac (24469240445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24469240445 : Int) * (24469240445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (598743727955223798025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F02AtanDown ^ 2) = (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) := pow_two q11EdgeS003G004082F02AtanDown
  have hBridge8 : (q11EdgeS003G004082F02AtanDown ^ 2) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F02AtanDown ^ 2)) = N3.frac (-598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F02AtanH2 = N3.frac (19104610198196264078247776346265340728182279245522853691001781062261808637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_67e460857ac2fdba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F02AtanH3 = N3.frac (9029130108633118337527021228638158405882424377839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_084845788476ebb9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-598743727955223798025 : Int) * (9029130108633118337527021228638158405882424377839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-5406135021435748104273380793314765202438965066691567981747217221967975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F02AtanDown ^ 2)) * q11EdgeS003G004082F02AtanH3) = N3.frac (-5406135021435748104273380793314765202438965066691567981747217221967975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-5406135021435748104273380793314765202438965066691567981747217221967975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19104610198196264078247776346265340728182279245522853691001781062261808637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082F02AtanDown ^ 2)) * q11EdgeS003G004082F02AtanH3)) = N3.frac (19104610198196264078247776346265340728182279245522853691001781062261808637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19104610198196264078247776346265340728182279245522853691001781062261808637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19104610198196264078247776346265340728182279245522853691001781062261808637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082F02AtanDown ^ 2)) * q11EdgeS003G004082F02AtanH3)) = q11EdgeS003G004082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F02AtanDown ^ 2) 2 3 q11EdgeS003G004082F02AtanH3 q11EdgeS003G004082F02AtanH2 q11EdgeS003G004082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d49fd3364485ad5a : q11EdgeS003G004082F02AtanH1 = N3.frac (1925106798838018823532133972353188777041632741224138078398293708901028727599592588521354017925791) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G004082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F02AtanH1_exact : hsum (-q11EdgeS003G004082F02AtanDown ^ 2) 1 5 = q11EdgeS003G004082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G004082F02AtanDown = N3.frac (24469240445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24469240445 : Int) * (24469240445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (598743727955223798025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F02AtanDown ^ 2) = (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) := pow_two q11EdgeS003G004082F02AtanDown
  have hBridge8 : (q11EdgeS003G004082F02AtanDown ^ 2) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F02AtanDown ^ 2)) = N3.frac (-598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F02AtanH1 = N3.frac (1925106798838018823532133972353188777041632741224138078398293708901028727599592588521354017925791) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d49fd3364485ad5a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F02AtanH2 = N3.frac (19104610198196264078247776346265340728182279245522853691001781062261808637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_67e460857ac2fdba
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-598743727955223798025 : Int) * (19104610198196264078247776346265340728182279245522853691001781062261808637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-2287753106239883628998895323243013869401417621122819483607116907302353085282282788428177708385 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F02AtanDown ^ 2)) * q11EdgeS003G004082F02AtanH2) = N3.frac (-2287753106239883628998895323243013869401417621122819483607116907302353085282282788428177708385) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-2287753106239883628998895323243013869401417621122819483607116907302353085282282788428177708385 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1925106798838018823532133972353188777041632741224138078398293708901028727599592588521354017925791 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082F02AtanDown ^ 2)) * q11EdgeS003G004082F02AtanH2)) = N3.frac (1925106798838018823532133972353188777041632741224138078398293708901028727599592588521354017925791) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1925106798838018823532133972353188777041632741224138078398293708901028727599592588521354017925791 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1925106798838018823532133972353188777041632741224138078398293708901028727599592588521354017925791 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082F02AtanDown ^ 2)) * q11EdgeS003G004082F02AtanH2)) = q11EdgeS003G004082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F02AtanDown ^ 2) 1 4 q11EdgeS003G004082F02AtanH2 q11EdgeS003G004082F02AtanH1 q11EdgeS003G004082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_efcc1bfac860d464 : q11EdgeS003G004082F02AtanH0 = N3.frac (1746405133201039719535312399325318689015491773571712210290800583336343553669651332797305368039026456784473839614465540457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G004082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F02AtanH0_exact : hsum (-q11EdgeS003G004082F02AtanDown ^ 2) 0 6 = q11EdgeS003G004082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G004082F02AtanDown = N3.frac (24469240445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24469240445 : Int) * (24469240445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (598743727955223798025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F02AtanDown ^ 2) = (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) := pow_two q11EdgeS003G004082F02AtanDown
  have hBridge8 : (q11EdgeS003G004082F02AtanDown ^ 2) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F02AtanDown ^ 2)) = N3.frac (-598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F02AtanH0 = N3.frac (1746405133201039719535312399325318689015491773571712210290800583336343553669651332797305368039026456784473839614465540457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_efcc1bfac860d464
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F02AtanH1 = N3.frac (1925106798838018823532133972353188777041632741224138078398293708901028727599592588521354017925791) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d49fd3364485ad5a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-598743727955223798025 : Int) * (1925106798838018823532133972353188777041632741224138078398293708901028727599592588521354017925791 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-1152645621448222487687587196250870467404822551971280326042125728762698339792952240140168897629321716581725011622362775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F02AtanDown ^ 2)) * q11EdgeS003G004082F02AtanH1) = N3.frac (-1152645621448222487687587196250870467404822551971280326042125728762698339792952240140168897629321716581725011622362775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-1152645621448222487687587196250870467404822551971280326042125728762698339792952240140168897629321716581725011622362775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1746405133201039719535312399325318689015491773571712210290800583336343553669651332797305368039026456784473839614465540457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082F02AtanDown ^ 2)) * q11EdgeS003G004082F02AtanH1)) = N3.frac (1746405133201039719535312399325318689015491773571712210290800583336343553669651332797305368039026456784473839614465540457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1746405133201039719535312399325318689015491773571712210290800583336343553669651332797305368039026456784473839614465540457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1746405133201039719535312399325318689015491773571712210290800583336343553669651332797305368039026456784473839614465540457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082F02AtanDown ^ 2)) * q11EdgeS003G004082F02AtanH1)) = q11EdgeS003G004082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F02AtanDown ^ 2) 0 5 q11EdgeS003G004082F02AtanH1 q11EdgeS003G004082F02AtanH0 q11EdgeS003G004082F02AtanH1_exact hBridge33
theorem q11EdgeS003G004082F02AtanP0_exact : (q11EdgeS003G004082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G004082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G004082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_18f17ca68f8a1189 : q11EdgeS003G004082F02AtanP1 = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G004082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F02AtanP1_exact : (q11EdgeS003G004082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G004082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G004082F02AtanP1 = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_18f17ca68f8a1189
  have hBridge2 : q11EdgeS003G004082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082F02AtanDown = N3.frac (24469240445) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24469240445 : Int) * (24469240445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (598743727955223798025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F02AtanDown ^ 2) = (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) := pow_two q11EdgeS003G004082F02AtanDown
  have hBridge10 : (q11EdgeS003G004082F02AtanDown ^ 2) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (598743727955223798025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (598743727955223798025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F02AtanP0 * (q11EdgeS003G004082F02AtanDown ^ 2)) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (598743727955223798025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (598743727955223798025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F02AtanP0 * (q11EdgeS003G004082F02AtanDown ^ 2)) = q11EdgeS003G004082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F02AtanDown ^ 2) 0 q11EdgeS003G004082F02AtanP0 q11EdgeS003G004082F02AtanP1 q11EdgeS003G004082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c721eab5c4c69599 : q11EdgeS003G004082F02AtanP2 = N3.frac (358494051765719043809619982663305993900625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G004082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F02AtanP2_exact : (q11EdgeS003G004082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G004082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G004082F02AtanP2 = N3.frac (358494051765719043809619982663305993900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c721eab5c4c69599
  have hBridge2 : q11EdgeS003G004082F02AtanP1 = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_18f17ca68f8a1189
  have hBridge3 : q11EdgeS003G004082F02AtanDown = N3.frac (24469240445) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24469240445 : Int) * (24469240445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (598743727955223798025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F02AtanDown ^ 2) = (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) := pow_two q11EdgeS003G004082F02AtanDown
  have hBridge10 : (q11EdgeS003G004082F02AtanDown ^ 2) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (598743727955223798025 : Int) * (598743727955223798025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (358494051765719043809619982663305993900625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F02AtanP1 * (q11EdgeS003G004082F02AtanDown ^ 2)) = N3.frac (358494051765719043809619982663305993900625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (358494051765719043809619982663305993900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (358494051765719043809619982663305993900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F02AtanP1 * (q11EdgeS003G004082F02AtanDown ^ 2)) = q11EdgeS003G004082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F02AtanDown ^ 2) 1 q11EdgeS003G004082F02AtanP1 q11EdgeS003G004082F02AtanP2 q11EdgeS003G004082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c30495cd9485de2d : q11EdgeS003G004082F02AtanP3 = N3.frac (214646065003979600822469249396399781801077286425877496921265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G004082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F02AtanP3_exact : (q11EdgeS003G004082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G004082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G004082F02AtanP3 = N3.frac (214646065003979600822469249396399781801077286425877496921265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c30495cd9485de2d
  have hBridge2 : q11EdgeS003G004082F02AtanP2 = N3.frac (358494051765719043809619982663305993900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c721eab5c4c69599
  have hBridge3 : q11EdgeS003G004082F02AtanDown = N3.frac (24469240445) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24469240445 : Int) * (24469240445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (598743727955223798025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F02AtanDown ^ 2) = (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) := pow_two q11EdgeS003G004082F02AtanDown
  have hBridge10 : (q11EdgeS003G004082F02AtanDown ^ 2) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (358494051765719043809619982663305993900625 : Int) * (598743727955223798025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (214646065003979600822469249396399781801077286425877496921265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F02AtanP2 * (q11EdgeS003G004082F02AtanDown ^ 2)) = N3.frac (214646065003979600822469249396399781801077286425877496921265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (214646065003979600822469249396399781801077286425877496921265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (214646065003979600822469249396399781801077286425877496921265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F02AtanP2 * (q11EdgeS003G004082F02AtanDown ^ 2)) = q11EdgeS003G004082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F02AtanDown ^ 2) 2 q11EdgeS003G004082F02AtanP2 q11EdgeS003G004082F02AtanP3 q11EdgeS003G004082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_613a27d386ce1e12 : q11EdgeS003G004082F02AtanP4 = N3.frac (128517985151402045472639934763755395904763725422982722328357086121995969702375390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G004082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F02AtanP4_exact : (q11EdgeS003G004082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G004082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G004082F02AtanP4 = N3.frac (128517985151402045472639934763755395904763725422982722328357086121995969702375390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_613a27d386ce1e12
  have hBridge2 : q11EdgeS003G004082F02AtanP3 = N3.frac (214646065003979600822469249396399781801077286425877496921265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c30495cd9485de2d
  have hBridge3 : q11EdgeS003G004082F02AtanDown = N3.frac (24469240445) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24469240445 : Int) * (24469240445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (598743727955223798025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F02AtanDown ^ 2) = (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) := pow_two q11EdgeS003G004082F02AtanDown
  have hBridge10 : (q11EdgeS003G004082F02AtanDown ^ 2) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (214646065003979600822469249396399781801077286425877496921265625 : Int) * (598743727955223798025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (128517985151402045472639934763755395904763725422982722328357086121995969702375390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F02AtanP3 * (q11EdgeS003G004082F02AtanDown ^ 2)) = N3.frac (128517985151402045472639934763755395904763725422982722328357086121995969702375390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (128517985151402045472639934763755395904763725422982722328357086121995969702375390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (128517985151402045472639934763755395904763725422982722328357086121995969702375390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F02AtanP3 * (q11EdgeS003G004082F02AtanDown ^ 2)) = q11EdgeS003G004082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F02AtanDown ^ 2) 3 q11EdgeS003G004082F02AtanP3 q11EdgeS003G004082F02AtanP4 q11EdgeS003G004082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_58e77b0cae9efd44 : q11EdgeS003G004082F02AtanP5 = N3.frac (76949337538844557872554727599616644968701430402397263612276445177991070542454330808739208872105478515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G004082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F02AtanP5_exact : (q11EdgeS003G004082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G004082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G004082F02AtanP5 = N3.frac (76949337538844557872554727599616644968701430402397263612276445177991070542454330808739208872105478515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_58e77b0cae9efd44
  have hBridge2 : q11EdgeS003G004082F02AtanP4 = N3.frac (128517985151402045472639934763755395904763725422982722328357086121995969702375390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_613a27d386ce1e12
  have hBridge3 : q11EdgeS003G004082F02AtanDown = N3.frac (24469240445) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24469240445 : Int) * (24469240445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (598743727955223798025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F02AtanDown ^ 2) = (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) := pow_two q11EdgeS003G004082F02AtanDown
  have hBridge10 : (q11EdgeS003G004082F02AtanDown ^ 2) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (128517985151402045472639934763755395904763725422982722328357086121995969702375390625 : Int) * (598743727955223798025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (76949337538844557872554727599616644968701430402397263612276445177991070542454330808739208872105478515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F02AtanP4 * (q11EdgeS003G004082F02AtanDown ^ 2)) = N3.frac (76949337538844557872554727599616644968701430402397263612276445177991070542454330808739208872105478515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76949337538844557872554727599616644968701430402397263612276445177991070542454330808739208872105478515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (76949337538844557872554727599616644968701430402397263612276445177991070542454330808739208872105478515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F02AtanP4 * (q11EdgeS003G004082F02AtanDown ^ 2)) = q11EdgeS003G004082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F02AtanDown ^ 2) 4 q11EdgeS003G004082F02AtanP4 q11EdgeS003G004082F02AtanP5 q11EdgeS003G004082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_92f43efb69e288dd : q11EdgeS003G004082F02AtanP6 = N3.frac (46072933221692636313643413155587874587171195930373434951043999952767388928475345298814360971349537504110111900480351806640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G004082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F02AtanP6_exact : (q11EdgeS003G004082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G004082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G004082F02AtanP6 = N3.frac (46072933221692636313643413155587874587171195930373434951043999952767388928475345298814360971349537504110111900480351806640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_92f43efb69e288dd
  have hBridge2 : q11EdgeS003G004082F02AtanP5 = N3.frac (76949337538844557872554727599616644968701430402397263612276445177991070542454330808739208872105478515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_58e77b0cae9efd44
  have hBridge3 : q11EdgeS003G004082F02AtanDown = N3.frac (24469240445) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24469240445 : Int) * (24469240445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (598743727955223798025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F02AtanDown ^ 2) = (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanDown) := pow_two q11EdgeS003G004082F02AtanDown
  have hBridge10 : (q11EdgeS003G004082F02AtanDown ^ 2) = N3.frac (598743727955223798025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76949337538844557872554727599616644968701430402397263612276445177991070542454330808739208872105478515625 : Int) * (598743727955223798025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (46072933221692636313643413155587874587171195930373434951043999952767388928475345298814360971349537504110111900480351806640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F02AtanP5 * (q11EdgeS003G004082F02AtanDown ^ 2)) = N3.frac (46072933221692636313643413155587874587171195930373434951043999952767388928475345298814360971349537504110111900480351806640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46072933221692636313643413155587874587171195930373434951043999952767388928475345298814360971349537504110111900480351806640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (46072933221692636313643413155587874587171195930373434951043999952767388928475345298814360971349537504110111900480351806640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F02AtanP5 * (q11EdgeS003G004082F02AtanDown ^ 2)) = q11EdgeS003G004082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F02AtanDown ^ 2) 5 q11EdgeS003G004082F02AtanP5 q11EdgeS003G004082F02AtanP6 q11EdgeS003G004082F02AtanP5_exact hBridge19
def q11EdgeS003G004082F02AtanSeries : QI := ⟨((12915319360177525860137177292429944351586792491682173952855606340641916559586778884909382059929864521537394117471990857807899415313508640845133874055787435 : Rat) / (693 * 2 ^ 507)), ((12915319360441609445342991572608659606408579577244562996878659429391113188944797592338698500890592840089797489686221845959791278860922548670831012937288789 : Rat) / (693 * 2 ^ 507))⟩
def q11EdgeS003G004082F02AtanShifted : QI := ⟨((12915319360177525860137177292429944351586792491682173952855606340641916559586778884909382059929864521537394117471990857807899415313508640845133874055787435 : Rat) / (693 * 2 ^ 507)), ((12915319360441609445342991572608659606408579577244562996878659429391113188944797592338698500890592840089797489686221845959791278860922548670831012937288789 : Rat) / (693 * 2 ^ 507))⟩
def q11EdgeS003G004082F02AtanPositive : QI := ⟨((42265468970079761587903104035961660459156207054302464117342506577756628770204699988492819287957363532575621238778404149066788545260058353801857599539688341021406756558267 : Rat) / (66089630126953125 * 2 ^ 507)), ((42265468970104946561301086488601508414574797311937520214374498361757999841523292832026079032824891453978955982617917546277048280910280116508586074777032362201274717350469 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS003G004082F02AtanValue : QI := ⟨((1678202623891 : Rat) / 1099511627776), ((1678202623893 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2e38b52b06057433 : q11EdgeS003G004082F02AtanSeries.lo = N3.frac (12915319360177525860137177292429944351586792491682173952855606340641916559586778884909382059929864521537394117471990857807899415313508640845133874055787435) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G004082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95509c189171a78a : q11EdgeS003G004082F02AtanSeries.hi = N3.frac (12915319360441609445342991572608659606408579577244562996878659429391113188944797592338698500890592840089797489686221845959791278860922548670831012937288789) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G004082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F02AtanSeries_exact : atser q11EdgeS003G004082F02AtanRatio = q11EdgeS003G004082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G004082F02AtanRatio q11EdgeS003G004082F02AtanDown q11EdgeS003G004082F02AtanUp q11EdgeS003G004082F02AtanH0 q11EdgeS003G004082F02AtanP6 q11EdgeS003G004082F02AtanSeries
    q11EdgeS003G004082F02AtanDown_exact q11EdgeS003G004082F02AtanUp_exact q11EdgeS003G004082F02AtanH0_exact q11EdgeS003G004082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F02AtanDown = N3.frac (24469240445) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G004082F02AtanUp = N3.frac (48938480891) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G004082F02AtanH0 = N3.frac (1746405133201039719535312399325318689015491773571712210290800583336343553669651332797305368039026456784473839614465540457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_efcc1bfac860d464
  have hBridge7 : q11EdgeS003G004082F02AtanP6 = N3.frac (46072933221692636313643413155587874587171195930373434951043999952767388928475345298814360971349537504110111900480351806640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_92f43efb69e288dd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (24469240445 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24469240445 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G004082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (24469240445 : Int) * (1746405133201039719535312399325318689015491773571712210290800583336343553669651332797305368039026456784473839614465540457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (42733207118678493421304922767281078777772248537445722523948002845203250721868460561531979498636156514775691924338723409609208183365 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanH0) = N3.frac (42733207118678493421304922767281078777772248537445722523948002845203250721868460561531979498636156514775691924338723409609208183365) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24469240445 : Int) * (46072933221692636313643413155587874587171195930373434951043999952767388928475345298814360971349537504110111900480351806640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1127369681008025607844479110494555898599997105598513058457662438618833882845694131371088972026975589327615503848709639354879600830078125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanP6) = N3.frac (1127369681008025607844479110494555898599997105598513058457662438618833882845694131371088972026975589327615503848709639354879600830078125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1127369681008025607844479110494555898599997105598513058457662438618833882845694131371088972026975589327615503848709639354879600830078125 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (86720744692925046757267623884196607584615161969116389112127879893756452526591856259314536309767353025201192603746895334990738525390625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanP6) / (13 : Rat)) = N3.frac (86720744692925046757267623884196607584615161969116389112127879893756452526591856259314536309767353025201192603746895334990738525390625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((42733207118678493421304922767281078777772248537445722523948002845203250721868460561531979498636156514775691924338723409609208183365 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (86720744692925046757267623884196607584615161969116389112127879893756452526591856259314536309767353025201192603746895334990738525390625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (12915319360177525860137177292429944351586792491682173952855606340641916559586778884909382059929864521537394117471990857807899415313508640845133874055787435 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanH0) - ((q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanP6) / (13 : Rat))) = N3.frac (12915319360177525860137177292429944351586792491682173952855606340641916559586778884909382059929864521537394117471990857807899415313508640845133874055787435) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((42733207118678493421304922767281078777772248537445722523948002845203250721868460561531979498636156514775691924338723409609208183365 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (86720744692925046757267623884196607584615161969116389112127879893756452526591856259314536309767353025201192603746895334990738525390625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (12915319360177525980332129436824059157159719195178672065132220829837231868996020417655825261786177296947341442809542150736752364106705575142297470247193685 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanH0) + ((q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanP6) / (13 : Rat))) = N3.frac (12915319360177525980332129436824059157159719195178672065132220829837231868996020417655825261786177296947341442809542150736752364106705575142297470247193685) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((48938480891 : Int) * 549755813888 - (24469240445 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G004082F02AtanUp - q11EdgeS003G004082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((12915319360177525980332129436824059157159719195178672065132220829837231868996020417655825261786177296947341442809542150736752364106705575142297470247193685 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 507 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (12915319360441609445342991572608659606408579577244562996878659429391113188944797592338698500890592840089797489686221845959791278860922548670831012937288789 : Int) * ((693 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanH0) + ((q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G004082F02AtanUp - q11EdgeS003G004082F02AtanDown)) = N3.frac (12915319360441609445342991572608659606408579577244562996878659429391113188944797592338698500890592840089797489686221845959791278860922548670831012937288789) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G004082F02AtanSeries.lo = N3.frac (12915319360177525860137177292429944351586792491682173952855606340641916559586778884909382059929864521537394117471990857807899415313508640845133874055787435) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e38b52b06057433
  have hBridge52 : q11EdgeS003G004082F02AtanSeries.hi = N3.frac (12915319360441609445342991572608659606408579577244562996878659429391113188944797592338698500890592840089797489686221845959791278860922548670831012937288789) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_95509c189171a78a
  have hInt53 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (12915319360177525860137177292429944351586792491682173952855606340641916559586778884909382059929864521537394117471990857807899415313508640845133874055787435 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (12915319360177525860137177292429944351586792491682173952855606340641916559586778884909382059929864521537394117471990857807899415313508640845133874055787435 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanH0) - ((q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanP6) / (13 : Rat))) = q11EdgeS003G004082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (12915319360441609445342991572608659606408579577244562996878659429391113188944797592338698500890592840089797489686221845959791278860922548670831012937288789 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (12915319360441609445342991572608659606408579577244562996878659429391113188944797592338698500890592840089797489686221845959791278860922548670831012937288789 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanH0) + ((q11EdgeS003G004082F02AtanDown * q11EdgeS003G004082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G004082F02AtanUp - q11EdgeS003G004082F02AtanDown)) = q11EdgeS003G004082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8b210f267995ef2b : q11EdgeS003G004082F02AtanShifted.lo = N3.frac (12915319360177525860137177292429944351586792491682173952855606340641916559586778884909382059929864521537394117471990857807899415313508640845133874055787435) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G004082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e367ee14327b85c0 : q11EdgeS003G004082F02AtanShifted.hi = N3.frac (12915319360441609445342991572608659606408579577244562996878659429391113188944797592338698500890592840089797489686221845959791278860922548670831012937288789) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G004082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F02AtanShifted_exact : atanS q11EdgeS003G004082F02AtanReduced = q11EdgeS003G004082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G004082F02AtanReduced q11EdgeS003G004082F02AtanRatio q11EdgeS003G004082F02AtanIndex q11EdgeS003G004082F02AtanSeries q11EdgeS003G004082F02AtanShifted
    q11EdgeS003G004082F02AtanIndex_exact q11EdgeS003G004082F02AtanRatio_exact q11EdgeS003G004082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F02AtanSeries.lo = N3.frac (12915319360177525860137177292429944351586792491682173952855606340641916559586778884909382059929864521537394117471990857807899415313508640845133874055787435) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e38b52b06057433
  have hBridge5 : q11EdgeS003G004082F02AtanSeries.hi = N3.frac (12915319360441609445342991572608659606408579577244562996878659429391113188944797592338698500890592840089797489686221845959791278860922548670831012937288789) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_95509c189171a78a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt8 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt9 : ((0 : Int) * ((693 * 2 ^ 507 : Nat) : Int) + (12915319360177525860137177292429944351586792491682173952855606340641916559586778884909382059929864521537394117471990857807899415313508640845133874055787435 : Int) * 1) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (12915319360177525860137177292429944351586792491682173952855606340641916559586778884909382059929864521537394117471990857807899415313508640845133874055787435 : Int) * 1 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G004082F02AtanSeries.lo) = N3.frac (12915319360177525860137177292429944351586792491682173952855606340641916559586778884909382059929864521537394117471990857807899415313508640845133874055787435) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : ((0 : Int) * ((693 * 2 ^ 507 : Nat) : Int) + (12915319360441609445342991572608659606408579577244562996878659429391113188944797592338698500890592840089797489686221845959791278860922548670831012937288789 : Int) * 1) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (12915319360441609445342991572608659606408579577244562996878659429391113188944797592338698500890592840089797489686221845959791278860922548670831012937288789 : Int) * 1 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G004082F02AtanSeries.hi) = N3.frac (12915319360441609445342991572608659606408579577244562996878659429391113188944797592338698500890592840089797489686221845959791278860922548670831012937288789) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G004082F02AtanShifted.lo = N3.frac (12915319360177525860137177292429944351586792491682173952855606340641916559586778884909382059929864521537394117471990857807899415313508640845133874055787435) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b210f267995ef2b
  have hBridge17 : q11EdgeS003G004082F02AtanShifted.hi = N3.frac (12915319360441609445342991572608659606408579577244562996878659429391113188944797592338698500890592840089797489686221845959791278860922548670831012937288789) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e367ee14327b85c0
  have hInt18 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : (12915319360177525860137177292429944351586792491682173952855606340641916559586778884909382059929864521537394117471990857807899415313508640845133874055787435 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (12915319360177525860137177292429944351586792491682173952855606340641916559586778884909382059929864521537394117471990857807899415313508640845133874055787435 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G004082F02AtanSeries.lo) = q11EdgeS003G004082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (12915319360441609445342991572608659606408579577244562996878659429391113188944797592338698500890592840089797489686221845959791278860922548670831012937288789 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (12915319360441609445342991572608659606408579577244562996878659429391113188944797592338698500890592840089797489686221845959791278860922548670831012937288789 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G004082F02AtanSeries.hi) = q11EdgeS003G004082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G004082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a25b769d2a5195d0 : q11EdgeS003G004082F02AtanPositive.lo = N3.frac (42265468970079761587903104035961660459156207054302464117342506577756628770204699988492819287957363532575621238778404149066788545260058353801857599539688341021406756558267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G004082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_64e8d59521eecf30 : q11EdgeS003G004082F02AtanPositive.hi = N3.frac (42265468970104946561301086488601508414574797311937520214374498361757999841523292832026079032824891453978955982617917546277048280910280116508586074777032362201274717350469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G004082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F02AtanPositive_exact : atanP q11EdgeS003G004082F02AtanMagnitude = q11EdgeS003G004082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G004082F02AtanMagnitude q11EdgeS003G004082F02AtanReduced q11EdgeS003G004082F02AtanShifted q11EdgeS003G004082F02AtanPositive
    q11EdgeS003G004082F02AtanReduced_exact q11EdgeS003G004082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F02AtanMagnitude = N3.frac (6159946672361809520941) (274174847175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt7 : (1 : Int) * 274174847175000000000 < (6159946672361809520941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5885771825186809520940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G004082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G004082F02AtanShifted.lo = N3.frac (12915319360177525860137177292429944351586792491682173952855606340641916559586778884909382059929864521537394117471990857807899415313508640845133874055787435) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b210f267995ef2b
  have hBridge24 : q11EdgeS003G004082F02AtanShifted.hi = N3.frac (12915319360441609445342991572608659606408579577244562996878659429391113188944797592338698500890592840089797489686221845959791278860922548670831012937288789) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e367ee14327b85c0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((693 * 2 ^ 507 : Nat) : Int) - (12915319360441609445342991572608659606408579577244562996878659429391113188944797592338698500890592840089797489686221845959791278860922548670831012937288789 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (42265468970079761587903104035961660459156207054302464117342506577756628770204699988492819287957363532575621238778404149066788545260058353801857599539688341021406756558267 : Int) * 100000000000000000000 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082F02AtanShifted.hi) = N3.frac (42265468970079761587903104035961660459156207054302464117342506577756628770204699988492819287957363532575621238778404149066788545260058353801857599539688341021406756558267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt42 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((693 * 2 ^ 507 : Nat) : Int) - (12915319360177525860137177292429944351586792491682173952855606340641916559586778884909382059929864521537394117471990857807899415313508640845133874055787435 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (42265468970104946561301086488601508414574797311937520214374498361757999841523292832026079032824891453978955982617917546277048280910280116508586074777032362201274717350469 : Int) * 200000000000000000000 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082F02AtanShifted.lo) = N3.frac (42265468970104946561301086488601508414574797311937520214374498361757999841523292832026079032824891453978955982617917546277048280910280116508586074777032362201274717350469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G004082F02AtanPositive.lo = N3.frac (42265468970079761587903104035961660459156207054302464117342506577756628770204699988492819287957363532575621238778404149066788545260058353801857599539688341021406756558267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a25b769d2a5195d0
  have hBridge46 : q11EdgeS003G004082F02AtanPositive.hi = N3.frac (42265468970104946561301086488601508414574797311937520214374498361757999841523292832026079032824891453978955982617917546277048280910280116508586074777032362201274717350469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_64e8d59521eecf30
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (42265468970079761587903104035961660459156207054302464117342506577756628770204699988492819287957363532575621238778404149066788545260058353801857599539688341021406756558267 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (42265468970079761587903104035961660459156207054302464117342506577756628770204699988492819287957363532575621238778404149066788545260058353801857599539688341021406756558267 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082F02AtanShifted.hi) = q11EdgeS003G004082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (42265468970104946561301086488601508414574797311937520214374498361757999841523292832026079032824891453978955982617917546277048280910280116508586074777032362201274717350469 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (42265468970104946561301086488601508414574797311937520214374498361757999841523292832026079032824891453978955982617917546277048280910280116508586074777032362201274717350469 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082F02AtanShifted.lo) = q11EdgeS003G004082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G004082F02AtanValue_exact : atanI q11EdgeS003G004082F02AtanArgument = q11EdgeS003G004082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G004082F02AtanArgument q11EdgeS003G004082F02AtanMagnitude q11EdgeS003G004082F02AtanPositive q11EdgeS003G004082F02AtanValue
    q11EdgeS003G004082F02AtanMagnitude_exact q11EdgeS003G004082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F02AtanArgument = N3.frac (6159946672361809520941) (274174847175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt7 : (0 : Int) * 274174847175000000000 ≤ (6159946672361809520941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6159946672361809520941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G004082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082F02AtanPositive.lo = N3.frac (42265468970079761587903104035961660459156207054302464117342506577756628770204699988492819287957363532575621238778404149066788545260058353801857599539688341021406756558267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a25b769d2a5195d0
  have hBridge10 : q11EdgeS003G004082F02AtanPositive.hi = N3.frac (42265468970104946561301086488601508414574797311937520214374498361757999841523292832026079032824891453978955982617917546277048280910280116508586074777032362201274717350469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_64e8d59521eecf30
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1678202623891 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (42265468970079761587903104035961660459156207054302464117342506577756628770204699988492819287957363532575621238778404149066788545260058353801857599539688341021406756558267 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25966283660360653799997314349858162970623452351646516015688468269536039913345342632692785060982170789290062621239706767298855859692519168855533656329537364784712559624192 rfl
  have hInt13 : (42265468970079761587903104035961660459156207054302464117342506577756628770204699988492819287957363532575621238778404149066788545260058353801857599539688341021406756558267 : Int) * 1099511627776 < ((1678202623891 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1724874680362323689250005717299139427888912613048844080892597625124857558681506324022378195632228391686066188579618540432925863773039637125382720860862635215287440375807 rfl
  have hBridge14 : (rdn q11EdgeS003G004082F02AtanPositive.lo) = N3.frac (1678202623891) 1099511627776 := root129_rdn_cert (1678202623891 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1678202623893 : Int)-1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) < (42265468970104946561301086488601508414574797311937520214374498361757999841523292832026079032824891453978955982617917546277048280910280116508586074777032362201274717350469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25966296415948620687074048026140514195606828795669844693913103616178146528357390950687708151678146041913297285832720732093862225281997878737249949517179016168480067026943 rfl
  have hInt17 : (42265468970104946561301086488601508414574797311937520214374498361757999841523292832026079032824891453978955982617917546277048280910280116508586074777032362201274717350469 : Int) * 1099511627776 ≤ (1678202623893 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1724861924774356802173272041016788202905536169025515402667962278482750943669458006027455104936253139062831523986604575637919498183560927243666427673220983831519932973056 rfl
  have hBridge18 : (rup q11EdgeS003G004082F02AtanPositive.hi) = N3.frac (1678202623893) 1099511627776 := root129_rup_cert (1678202623893 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G004082F02AtanValue.lo = N3.frac (1678202623891) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G004082F02AtanValue.hi = N3.frac (1678202623893) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1678202623891 : Int) * 1099511627776 = (1678202623891 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G004082F02AtanPositive.lo) = q11EdgeS003G004082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1678202623893 : Int) * 1099511627776 = (1678202623893 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G004082F02AtanPositive.hi) = q11EdgeS003G004082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G004082F02 : EV := ⟨⟨((1757617421485 : Rat) / 549755813888), ((3515234843115 : Rat) / 1099511627776)⟩, ⟨((109042817613 : Rat) / 68719476736), ((3489370163675 : Rat) / 2199023255552)⟩, ⟨((1678202623891 : Rat) / 1099511627776), ((1678202623893 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G004082F02AtU_exact : edge q11EdgeS003G004082F02U q11EdgeS003G004082Y = q11EdgeS003G004082F02 := by
  refine q11Edge082_exact q11EdgeS003G004082F02U q11EdgeS003G004082Y q11EdgeS003G004082F02LogArgument q11EdgeS003G004082F02AtanArgument q11EdgeS003G004082F02LogValue q11EdgeS003G004082F02AtanValue q11EdgeS003G004082F02
    q11EdgeS003G004082F02LogArgument_exact q11EdgeS003G004082F02AtanArgument_exact q11EdgeS003G004082F02LogValue_exact q11EdgeS003G004082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F02U = N3.frac (6159946672361809520941) (1261467645059924045000) := rfl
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
  have hInt18 : (0 : Int) * 1261467645059924045000 ≤ (6159946672361809520941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6159946672361809520941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G004082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252293529011984809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252293529011984808 rfl
  have hInt22 : (0 : Int) * 252293529011984809 ≤ (54834969435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54834969435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G004082F02LogValue.lo = N3.frac (109042817613) (34359738368) := rfl
  have hBridge25 : q11EdgeS003G004082F02LogValue.hi = N3.frac (3489370163675) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (109042817613 : Int) * (68719476736 : Int) = (109042817613 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F02LogValue.lo) = N3.frac (109042817613) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3489370163675 : Int) * (2199023255552 : Int) = (3489370163675 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F02LogValue.hi) = N3.frac (3489370163675) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G004082F02AtanValue.lo = N3.frac (1678202623891) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G004082F02AtanValue.hi = N3.frac (1678202623893) (1099511627776) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((109042817613 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (40323340877 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F02LogValue.lo) - (1 : Rat)) = N3.frac (40323340877) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86687396487912155736304517120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6159946672361809520941 : Int) * (40323340877 : Int) * (86687396487912155736304517120000 : Int) = (248389629453787079989448012805257 : Int) * 1261467645059924045000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS003G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F02LogValue.lo) - (1 : Rat))) = N3.frac (248389629453787079989448012805257) (86687396487912155736304517120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (54834969435000000 : Int) * (1678202623891 : Int) * (4334369824395607786815225856 : Int) = (1437877962293746652681015625 : Int) * 252293529011984809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G004082Y * q11EdgeS003G004082F02AtanValue.lo) = N3.frac (1437877962293746652681015625) (4334369824395607786815225856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86687396487912155736304517120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86687396487912155736304517120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((248389629453787079989448012805257 : Int) * 4334369824395607786815225856 + (1437877962293746652681015625 : Int) * 86687396487912155736304517120000) * (86687396487912155736304517120000 : Int) = (277147188699662013043068325305257 : Int) * 86687396487912155736304517120000 * 4334369824395607786815225856 := rfl
  have hBridge57 : ((q11EdgeS003G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F02AtanValue.lo)) = N3.frac (277147188699662013043068325305257) (86687396487912155736304517120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3489370163675 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1290346908123 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F02LogValue.hi) - (1 : Rat)) = N3.frac (1290346908123) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6159946672361809520941 : Int) * (1290346908123 : Int) * (2773996687613188983561744547840000 : Int) = (7948468142884623413331683171503743 : Int) * 1261467645059924045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F02LogValue.hi) - (1 : Rat))) = N3.frac (7948468142884623413331683171503743) (2773996687613188983561744547840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (54834969435000000 : Int) * (1678202623893 : Int) * (4334369824395607786815225856 : Int) = (1437877962295460245475859375 : Int) * 252293529011984809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G004082Y * q11EdgeS003G004082F02AtanValue.hi) = N3.frac (1437877962295460245475859375) (4334369824395607786815225856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7948468142884623413331683171503743 : Int) * 4334369824395607786815225856 + (1437877962295460245475859375 : Int) * 2773996687613188983561744547840000) * (2773996687613188983561744547840000 : Int) = (8868710038753717970436233171503743 : Int) * 2773996687613188983561744547840000 * 4334369824395607786815225856 := rfl
  have hBridge77 : ((q11EdgeS003G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F02AtanValue.hi)) = N3.frac (8868710038753717970436233171503743) (2773996687613188983561744547840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86687396487912155736304517120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3515234842970 : Int) * 86687396487912155736304517120000 ≤ (277147188699662013043068325305257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43596469154403583544539513618432 rfl
  have hInt80 : (277147188699662013043068325305257 : Int) * 1099511627776 < ((3515234842970 : Int)+1) * 86687396487912155736304517120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43090927333508572191765003501567 rfl
  have hBridge81 : (rdn ((q11EdgeS003G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F02AtanValue.lo))) = N3.frac (3515234842970) 1099511627776 := root129_rdn_cert (3515234842970 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2773996687613188983561744547840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3515234843115 : Int)-1) * 2773996687613188983561744547840000 < (8868710038753717970436233171503743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2748444298463558651480176033005567 rfl
  have hInt84 : (8868710038753717970436233171503743 : Int) * 1099511627776 ≤ (3515234843115 : Int) * 2773996687613188983561744547840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25552389149630332081568514834432 rfl
  have hBridge85 : (rup ((q11EdgeS003G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F02AtanValue.hi))) = N3.frac (3515234843115) 1099511627776 := root129_rup_cert (3515234843115 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G004082F02.g.lo = N3.frac (1757617421485) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3515234842970 : Int) * 549755813888 = (1757617421485 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F02AtanValue.lo))) = q11EdgeS003G004082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G004082F02.g.hi = N3.frac (3515234843115) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3515234843115 : Int) * 1099511627776 = (3515234843115 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F02AtanValue.hi))) = q11EdgeS003G004082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G004082F02.l.lo = N3.frac (109042817613) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (109042817613 : Int) * 68719476736 = (109042817613 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F02LogValue.lo) = q11EdgeS003G004082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G004082F02.l.hi = N3.frac (3489370163675) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3489370163675 : Int) * 2199023255552 = (3489370163675 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F02LogValue.hi) = q11EdgeS003G004082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G004082F02.a.lo = N3.frac (1678202623891) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1678202623891 : Int) * 1099511627776 = (1678202623891 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G004082F02AtanValue.lo = q11EdgeS003G004082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G004082F02.a.hi = N3.frac (1678202623893) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1678202623893 : Int) * 1099511627776 = (1678202623893 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G004082F02AtanValue.hi = q11EdgeS003G004082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G004082F02_exact : edge (q11EdgeS003G004082X + frequencyEdge 2) q11EdgeS003G004082Y = q11EdgeS003G004082F02 := by
  rw [q11EdgeS003G004082F02U_exact]
  exact q11EdgeS003G004082F02AtU_exact

end Li2Lean.P0.Q11Data
end
