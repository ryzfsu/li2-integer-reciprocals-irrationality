/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G005.Coordinates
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
def q11EdgeS001G005082F04U : Rat := ((34558509079494193331581 : Rat) / 5006094321461720845000)
def q11EdgeS001G005082F04LogArgument : Rat := ((1194450345953369649130013218896777128211959561 : Rat) / 25060980355371287241296828628707514025000000)
def q11EdgeS001G005082F04AtanArgument : Rat := ((34558509079494193331581 : Rat) / 399745113650000000000)
theorem q11EdgeS001G005082F04U_exact : q11EdgeS001G005082X + frequencyEdge 4 = q11EdgeS001G005082F04U := by
  have hBridge1 : q11EdgeS001G005082X = N3.frac (12031084632916449529081) (5006094321461720845000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031084632916449529081 : Int) * 2 + (9 : Int) * 5006094321461720845000) * (5006094321461720845000 : Int) = (34558509079494193331581 : Int) * 5006094321461720845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G005082X + frequencyEdge 4) = N3.frac (34558509079494193331581) (5006094321461720845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G005082F04U = N3.frac (34558509079494193331581) (5006094321461720845000) := rfl
  have hInt9 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34558509079494193331581 : Int) * 5006094321461720845000 = (34558509079494193331581 : Int) * 5006094321461720845000 := rfl
  have hBridge12 : (q11EdgeS001G005082X + frequencyEdge 4) = q11EdgeS001G005082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G005082F04LogArgument_exact : q11EdgeS001G005082F04U ^ 2 + q11EdgeS001G005082Y ^ 2 = q11EdgeS001G005082F04LogArgument := by
  have hBridge1 : q11EdgeS001G005082F04U = N3.frac (34558509079494193331581) (5006094321461720845000) := rfl
  have hInt2 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34558509079494193331581 : Int) * (34558509079494193331581 : Int) * (25060980355371287241296828628707514025000000 : Int) = (1194290549797482597713690718896777128211959561 : Int) * 5006094321461720845000 * 5006094321461720845000 := rfl
  have hBridge6 : (q11EdgeS001G005082F04U * q11EdgeS001G005082F04U) = N3.frac (1194290549797482597713690718896777128211959561) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F04U ^ 2) = (q11EdgeS001G005082F04U * q11EdgeS001G005082F04U) := pow_two q11EdgeS001G005082F04U
  have hBridge8 : (q11EdgeS001G005082F04U ^ 2) = N3.frac (1194290549797482597713690718896777128211959561) (25060980355371287241296828628707514025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt10 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002439214214851489651873145148300561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79949022730000000 : Int) * (79949022730000000 : Int) * (1002439214214851489651873145148300561 : Int) = (6391846235482056652900000000000000 : Int) * 1001218864292344169 * 1001218864292344169 := rfl
  have hBridge14 : (q11EdgeS001G005082Y * q11EdgeS001G005082Y) = N3.frac (6391846235482056652900000000000000) (1002439214214851489651873145148300561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G005082Y ^ 2) = (q11EdgeS001G005082Y * q11EdgeS001G005082Y) := pow_two q11EdgeS001G005082Y
  have hBridge16 : (q11EdgeS001G005082Y ^ 2) = N3.frac (6391846235482056652900000000000000) (1002439214214851489651873145148300561) := hBridge15.trans hBridge14
  have hInt17 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002439214214851489651873145148300561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1194290549797482597713690718896777128211959561 : Int) * 1002439214214851489651873145148300561 + (6391846235482056652900000000000000 : Int) * 25060980355371287241296828628707514025000000) * (25060980355371287241296828628707514025000000 : Int) = (1194450345953369649130013218896777128211959561 : Int) * 25060980355371287241296828628707514025000000 * 1002439214214851489651873145148300561 := rfl
  have hBridge21 : ((q11EdgeS001G005082F04U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = N3.frac (1194450345953369649130013218896777128211959561) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G005082F04LogArgument = N3.frac (1194450345953369649130013218896777128211959561) (25060980355371287241296828628707514025000000) := rfl
  have hInt23 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1194450345953369649130013218896777128211959561 : Int) * 25060980355371287241296828628707514025000000 = (1194450345953369649130013218896777128211959561 : Int) * 25060980355371287241296828628707514025000000 := rfl
  have hBridge26 : ((q11EdgeS001G005082F04U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = q11EdgeS001G005082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G005082F04AtanArgument_exact : q11EdgeS001G005082F04U / q11EdgeS001G005082Y = q11EdgeS001G005082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G005082F04U = N3.frac (34558509079494193331581) (5006094321461720845000) := rfl
  have hBridge2 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79949022730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34558509079494193331581 : Int) * 1001218864292344169 * (399745113650000000000 : Int) = (34558509079494193331581 : Int) * 5006094321461720845000 * (79949022730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G005082F04U / q11EdgeS001G005082Y) = N3.frac (34558509079494193331581) (399745113650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G005082F04AtanArgument = N3.frac (34558509079494193331581) (399745113650000000000) := rfl
  have hInt10 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34558509079494193331581 : Int) * 399745113650000000000 = (34558509079494193331581 : Int) * 399745113650000000000 := rfl
  have hBridge13 : (q11EdgeS001G005082F04U / q11EdgeS001G005082Y) = q11EdgeS001G005082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G005082F04LogK : Int := 6
def q11EdgeS001G005082F04LogDown : Rat := ((818822743535 : Rat) / 1099511627776)
def q11EdgeS001G005082F04LogUp : Rat := ((51176421471 : Rat) / 68719476736)
def q11EdgeS001G005082F04LogY : Rat := ((-280688884241 : Rat) / 1918334371311)
theorem q11EdgeS001G005082F04LogK_exact : logRed q11EdgeS001G005082F04LogArgument = q11EdgeS001G005082F04LogK := by
  have hBridge1 : q11EdgeS001G005082F04LogArgument = N3.frac (1194450345953369649130013218896777128211959561) (25060980355371287241296828628707514025000000) := rfl
  have hInt2 : (25060980355371287241296828628707514025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6551064420057172861955274952462762755021959 : Int) * 1194450345953369649130013218896777128211959561 + (312235237885376494568303391294654540036988439 : Int) * 25060980355371287241296828628707514025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G005082F04LogArgument.num = (1194450345953369649130013218896777128211959561 : Int) ∧ q11EdgeS001G005082F04LogArgument.den = (25060980355371287241296828628707514025000000 : Nat) := N3.canonical hInt2 (-6551064420057172861955274952462762755021959) (312235237885376494568303391294654540036988439) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1194450345953369649130013218896777128211959561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1194450345953369649130013218896777128211959561 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1194450345953369649130013218896777128211959561 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25060980355371287241296828628707514025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25060980355371287241296828628707514025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25060980355371287241296828628707514025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (801951371371881191721498516118640448800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1194450345953369649130013218896777128211959561 : Int) * 1 * (801951371371881191721498516118640448800000000 : Int) = (1194450345953369649130013218896777128211959561 : Int) * 25060980355371287241296828628707514025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G005082F04LogArgument / pow2z (5 : Int)) = N3.frac (1194450345953369649130013218896777128211959561) (801951371371881191721498516118640448800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (801951371371881191721498516118640448800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 801951371371881191721498516118640448799999999 rfl
  have hInt41 : (4 : Int) * 801951371371881191721498516118640448800000000 < (1194450345953369649130013218896777128211959561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 375545552372584180504045592215769589435878682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G005082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G005082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G005082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1194450345953369649130013218896777128211959561 : Int) - (Nat.log2 25060980355371287241296828628707514025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G005082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G005082F04LogDown_exact : rdn (q11EdgeS001G005082F04LogArgument / pow2z q11EdgeS001G005082F04LogK) = q11EdgeS001G005082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G005082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G005082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F04LogArgument = N3.frac (1194450345953369649130013218896777128211959561) (25060980355371287241296828628707514025000000) := rfl
  have hInt10 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1603902742743762383442997032237280897600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1194450345953369649130013218896777128211959561 : Int) * 1 * (1603902742743762383442997032237280897600000000 : Int) = (1194450345953369649130013218896777128211959561 : Int) * 25060980355371287241296828628707514025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F04LogArgument / pow2z q11EdgeS001G005082F04LogK) = N3.frac (1194450345953369649130013218896777128211959561) (1603902742743762383442997032237280897600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1603902742743762383442997032237280897600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818822743535 : Int) * 1603902742743762383442997032237280897600000000 ≤ (1194450345953369649130013218896777128211959561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36969188249327346199639479338912249796366336 rfl
  have hInt18 : (1194450345953369649130013218896777128211959561 : Int) * 1099511627776 < ((818822743535 : Int)+1) * 1603902742743762383442997032237280897600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566933554494435037243357552898368647803633663 rfl
  have hBridge19 : (rdn (q11EdgeS001G005082F04LogArgument / pow2z q11EdgeS001G005082F04LogK)) = N3.frac (818822743535) 1099511627776 := root129_rdn_cert (818822743535 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082F04LogDown = N3.frac (818822743535) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818822743535 : Int) * 1099511627776 = (818822743535 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G005082F04LogArgument / pow2z q11EdgeS001G005082F04LogK)) = q11EdgeS001G005082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082F04LogUp_exact : rup (q11EdgeS001G005082F04LogArgument / pow2z q11EdgeS001G005082F04LogK) = q11EdgeS001G005082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G005082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G005082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F04LogArgument = N3.frac (1194450345953369649130013218896777128211959561) (25060980355371287241296828628707514025000000) := rfl
  have hInt10 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1603902742743762383442997032237280897600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1194450345953369649130013218896777128211959561 : Int) * 1 * (1603902742743762383442997032237280897600000000 : Int) = (1194450345953369649130013218896777128211959561 : Int) * 25060980355371287241296828628707514025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F04LogArgument / pow2z q11EdgeS001G005082F04LogK) = N3.frac (1194450345953369649130013218896777128211959561) (1603902742743762383442997032237280897600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1603902742743762383442997032237280897600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818822743536 : Int)-1) * 1603902742743762383442997032237280897600000000 < (1194450345953369649130013218896777128211959561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36969188249327346199639479338912249796366335 rfl
  have hInt18 : (1194450345953369649130013218896777128211959561 : Int) * 1099511627776 ≤ (818822743536 : Int) * 1603902742743762383442997032237280897600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1566933554494435037243357552898368647803633664 rfl
  have hBridge19 : (rup (q11EdgeS001G005082F04LogArgument / pow2z q11EdgeS001G005082F04LogK)) = N3.frac (818822743536) 1099511627776 := root129_rup_cert (818822743536 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082F04LogUp = N3.frac (51176421471) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818822743536 : Int) * 68719476736 = (51176421471 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G005082F04LogArgument / pow2z q11EdgeS001G005082F04LogK)) = q11EdgeS001G005082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082F04LogY_exact : logCoordinate q11EdgeS001G005082F04LogDown = q11EdgeS001G005082F04LogY := by
  have hBridge1 : q11EdgeS001G005082F04LogDown = N3.frac (818822743535) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((818822743535 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280688884241 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G005082F04LogDown - (1 : Rat)) = N3.frac (-280688884241) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((818822743535 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918334371311 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G005082F04LogDown + (1 : Rat)) = N3.frac (1918334371311) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280688884241 : Int) * 1099511627776 * (1918334371311 : Int) = (-280688884241 : Int) * 1099511627776 * (1918334371311 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G005082F04LogDown - (1 : Rat)) / (q11EdgeS001G005082F04LogDown + (1 : Rat))) = N3.frac (-280688884241) (1918334371311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G005082F04LogDown = ((q11EdgeS001G005082F04LogDown - (1 : Rat)) / (q11EdgeS001G005082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G005082F04LogDown = N3.frac (-280688884241) (1918334371311) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G005082F04LogY = N3.frac (-280688884241) (1918334371311) := rfl
  have hInt23 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280688884241 : Int) * 1918334371311 = (-280688884241 : Int) * 1918334371311 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G005082F04LogDown = q11EdgeS001G005082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G005082F04LogH0 : Rat := ((261717195165041275637093307165558129479026032749022604238436917974693946699815901229395165475634023446215994193968750467187852 : Rat) / 259838686309137769776604053864565719055875857250291383747810301550646139601080769386276253834558134824253727608509668900676385)
def q11EdgeS001G005082F04LogH1 : Rat := ((23843105391958336733283020383349359828147018386067593100005740314916829371224578230023112412801136907 : Rat) / 70608208963812538553791067149356177643422463835851693077839410711795034307946561644194590191242653185)
def q11EdgeS001G005082F04LogH2 : Rat := ((3897072628551320640181606272206094268867749023873551142428539229403455072352 : Rat) / 19186978058940760320305903558115457317519103978816622139309701197412097653985)
def q11EdgeS001G005082F04LogH3 : Rat := ((151490944074099447982172085019308855195511136515831 : Rat) / 1042768631117523161623841914641380052586963981199757)
def q11EdgeS001G005082F04LogH4 : Rat := ((4576572289923664811306740 : Rat) / 40480074361684865818445931)
def q11EdgeS001G005082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082F04LogP1 : Rat := ((78786249736457498146081 : Rat) / 3680006760153169619858721)
def q11EdgeS001G005082F04LogP2 : Rat := ((6207273147535449196077998655922899552015658561 : Rat) / 13542449754773028073036907982355585098531999755841)
def q11EdgeS001G005082F04LogP3 : Rat := ((489047772384134489232357475442047145907705733924573539114339796249441 : Rat) / 49836306646599377455340009241858330694854815529393823738466756356914539361)
def q11EdgeS001G005082F04LogP4 : Rat := ((38530239928114642442082103390405188834422332414988790919162325308505174171863974534532590721 : Rat) / 183397945360552048191665109478847214658240165807406995007375092757909180020640419855050883613617281)
def q11EdgeS001G005082F04LogP5 : Rat := ((3035653105382066420415394085159518274457735973398065809354253233060274388918794225864252821397443154824731443114401 : Rat) / 674905678725033168250919620427443426119158070779977620124182601430249713249560439964353906063787363179879811970154984157601)
def q11EdgeS001G005082F04LogP6 : Rat := ((239167723673884216362444133162759904892756469023006519738565357155282993187938188853995326750052384153644608637348773289761682170292812481 : Rat) / 2483657460173885286638406994873421359570156340074676851328317755338905556924602397433476421865330739644114854721977627510114435691954239274818288321)
theorem q11EdgeS001G005082F04LogH6_exact : hsum (q11EdgeS001G005082F04LogY ^ 2) 6 0 = q11EdgeS001G005082F04LogH6 := by
  have hBridge1 : q11EdgeS001G005082F04LogY = N3.frac (-280688884241) (1918334371311) := rfl
  have hInt2 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280688884241 : Int) * (-280688884241 : Int) * (3680006760153169619858721 : Int) = (78786249736457498146081 : Int) * 1918334371311 * 1918334371311 := rfl
  have hBridge6 : (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) = N3.frac (78786249736457498146081) (3680006760153169619858721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F04LogY ^ 2) = (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) := pow_two q11EdgeS001G005082F04LogY
  have hBridge8 : (q11EdgeS001G005082F04LogY ^ 2) = N3.frac (78786249736457498146081) (3680006760153169619858721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G005082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G005082F04LogH5_exact : hsum (q11EdgeS001G005082F04LogY ^ 2) 5 1 = q11EdgeS001G005082F04LogH5 := by
  have hBridge1 : q11EdgeS001G005082F04LogY = N3.frac (-280688884241) (1918334371311) := rfl
  have hInt2 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280688884241 : Int) * (-280688884241 : Int) * (3680006760153169619858721 : Int) = (78786249736457498146081 : Int) * 1918334371311 * 1918334371311 := rfl
  have hBridge6 : (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) = N3.frac (78786249736457498146081) (3680006760153169619858721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F04LogY ^ 2) = (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) := pow_two q11EdgeS001G005082F04LogY
  have hBridge8 : (q11EdgeS001G005082F04LogY ^ 2) = N3.frac (78786249736457498146081) (3680006760153169619858721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78786249736457498146081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3680006760153169619858721 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G005082F04LogY ^ 2) * q11EdgeS001G005082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082F04LogY ^ 2) * q11EdgeS001G005082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082F04LogY ^ 2) * q11EdgeS001G005082F04LogH6)) = q11EdgeS001G005082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F04LogY ^ 2) 5 0 q11EdgeS001G005082F04LogH6 q11EdgeS001G005082F04LogH5 q11EdgeS001G005082F04LogH6_exact hBridge32
theorem q11EdgeS001G005082F04LogH4_exact : hsum (q11EdgeS001G005082F04LogY ^ 2) 4 2 = q11EdgeS001G005082F04LogH4 := by
  have hBridge1 : q11EdgeS001G005082F04LogY = N3.frac (-280688884241) (1918334371311) := rfl
  have hInt2 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280688884241 : Int) * (-280688884241 : Int) * (3680006760153169619858721 : Int) = (78786249736457498146081 : Int) * 1918334371311 * 1918334371311 := rfl
  have hBridge6 : (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) = N3.frac (78786249736457498146081) (3680006760153169619858721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F04LogY ^ 2) = (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) := pow_two q11EdgeS001G005082F04LogY
  have hBridge8 : (q11EdgeS001G005082F04LogY ^ 2) = N3.frac (78786249736457498146081) (3680006760153169619858721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F04LogH4 = N3.frac (4576572289923664811306740) (40480074361684865818445931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40480074361684865818445931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78786249736457498146081 : Int) * (1 : Int) * (40480074361684865818445931 : Int) = (78786249736457498146081 : Int) * 3680006760153169619858721 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G005082F04LogY ^ 2) * q11EdgeS001G005082F04LogH5) = N3.frac (78786249736457498146081) (40480074361684865818445931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40480074361684865818445931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40480074361684865818445931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40480074361684865818445931 + (78786249736457498146081 : Int) * 9) * (40480074361684865818445931 : Int) = (4576572289923664811306740 : Int) * 9 * 40480074361684865818445931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082F04LogY ^ 2) * q11EdgeS001G005082F04LogH5)) = N3.frac (4576572289923664811306740) (40480074361684865818445931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40480074361684865818445931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40480074361684865818445931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4576572289923664811306740 : Int) * 40480074361684865818445931 = (4576572289923664811306740 : Int) * 40480074361684865818445931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082F04LogY ^ 2) * q11EdgeS001G005082F04LogH5)) = q11EdgeS001G005082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F04LogY ^ 2) 4 1 q11EdgeS001G005082F04LogH5 q11EdgeS001G005082F04LogH4 q11EdgeS001G005082F04LogH5_exact hBridge32
theorem q11EdgeS001G005082F04LogH3_exact : hsum (q11EdgeS001G005082F04LogY ^ 2) 3 3 = q11EdgeS001G005082F04LogH3 := by
  have hBridge1 : q11EdgeS001G005082F04LogY = N3.frac (-280688884241) (1918334371311) := rfl
  have hInt2 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280688884241 : Int) * (-280688884241 : Int) * (3680006760153169619858721 : Int) = (78786249736457498146081 : Int) * 1918334371311 * 1918334371311 := rfl
  have hBridge6 : (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) = N3.frac (78786249736457498146081) (3680006760153169619858721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F04LogY ^ 2) = (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) := pow_two q11EdgeS001G005082F04LogY
  have hBridge8 : (q11EdgeS001G005082F04LogY ^ 2) = N3.frac (78786249736457498146081) (3680006760153169619858721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F04LogH3 = N3.frac (151490944074099447982172085019308855195511136515831) (1042768631117523161623841914641380052586963981199757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F04LogH4 = N3.frac (4576572289923664811306740) (40480074361684865818445931) := rfl
  have hInt19 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40480074361684865818445931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148966947302503308803405987805911436083851997314251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78786249736457498146081 : Int) * (4576572289923664811306740 : Int) * (148966947302503308803405987805911436083851997314251 : Int) = (360570967370877025538013887628202730237019885940 : Int) * 3680006760153169619858721 * 40480074361684865818445931 := rfl
  have hBridge23 : ((q11EdgeS001G005082F04LogY ^ 2) * q11EdgeS001G005082F04LogH4) = N3.frac (360570967370877025538013887628202730237019885940) (148966947302503308803405987805911436083851997314251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148966947302503308803405987805911436083851997314251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1042768631117523161623841914641380052586963981199757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148966947302503308803405987805911436083851997314251 + (360570967370877025538013887628202730237019885940 : Int) * 7) * (1042768631117523161623841914641380052586963981199757 : Int) = (151490944074099447982172085019308855195511136515831 : Int) * 7 * 148966947302503308803405987805911436083851997314251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082F04LogY ^ 2) * q11EdgeS001G005082F04LogH4)) = N3.frac (151490944074099447982172085019308855195511136515831) (1042768631117523161623841914641380052586963981199757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1042768631117523161623841914641380052586963981199757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1042768631117523161623841914641380052586963981199757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151490944074099447982172085019308855195511136515831 : Int) * 1042768631117523161623841914641380052586963981199757 = (151490944074099447982172085019308855195511136515831 : Int) * 1042768631117523161623841914641380052586963981199757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082F04LogY ^ 2) * q11EdgeS001G005082F04LogH4)) = q11EdgeS001G005082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F04LogY ^ 2) 3 2 q11EdgeS001G005082F04LogH4 q11EdgeS001G005082F04LogH3 q11EdgeS001G005082F04LogH4_exact hBridge32
theorem q11EdgeS001G005082F04LogH2_exact : hsum (q11EdgeS001G005082F04LogY ^ 2) 2 4 = q11EdgeS001G005082F04LogH2 := by
  have hBridge1 : q11EdgeS001G005082F04LogY = N3.frac (-280688884241) (1918334371311) := rfl
  have hInt2 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280688884241 : Int) * (-280688884241 : Int) * (3680006760153169619858721 : Int) = (78786249736457498146081 : Int) * 1918334371311 * 1918334371311 := rfl
  have hBridge6 : (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) = N3.frac (78786249736457498146081) (3680006760153169619858721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F04LogY ^ 2) = (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) := pow_two q11EdgeS001G005082F04LogY
  have hBridge8 : (q11EdgeS001G005082F04LogY ^ 2) = N3.frac (78786249736457498146081) (3680006760153169619858721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F04LogH2 = N3.frac (3897072628551320640181606272206094268867749023873551142428539229403455072352) (19186978058940760320305903558115457317519103978816622139309701197412097653985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F04LogH3 = N3.frac (151490944074099447982172085019308855195511136515831) (1042768631117523161623841914641380052586963981199757) := rfl
  have hInt19 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1042768631117523161623841914641380052586963981199757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3837395611788152064061180711623091463503820795763324427861940239482419530797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78786249736457498146081 : Int) * (151490944074099447982172085019308855195511136515831 : Int) * (3837395611788152064061180711623091463503820795763324427861940239482419530797 : Int) = (11935403352633715224085112116600561072785645622045342913319797984207108311 : Int) * 3680006760153169619858721 * 1042768631117523161623841914641380052586963981199757 := rfl
  have hBridge23 : ((q11EdgeS001G005082F04LogY ^ 2) * q11EdgeS001G005082F04LogH3) = N3.frac (11935403352633715224085112116600561072785645622045342913319797984207108311) (3837395611788152064061180711623091463503820795763324427861940239482419530797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3837395611788152064061180711623091463503820795763324427861940239482419530797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19186978058940760320305903558115457317519103978816622139309701197412097653985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3837395611788152064061180711623091463503820795763324427861940239482419530797 + (11935403352633715224085112116600561072785645622045342913319797984207108311 : Int) * 5) * (19186978058940760320305903558115457317519103978816622139309701197412097653985 : Int) = (3897072628551320640181606272206094268867749023873551142428539229403455072352 : Int) * 5 * 3837395611788152064061180711623091463503820795763324427861940239482419530797 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082F04LogY ^ 2) * q11EdgeS001G005082F04LogH3)) = N3.frac (3897072628551320640181606272206094268867749023873551142428539229403455072352) (19186978058940760320305903558115457317519103978816622139309701197412097653985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19186978058940760320305903558115457317519103978816622139309701197412097653985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19186978058940760320305903558115457317519103978816622139309701197412097653985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3897072628551320640181606272206094268867749023873551142428539229403455072352 : Int) * 19186978058940760320305903558115457317519103978816622139309701197412097653985 = (3897072628551320640181606272206094268867749023873551142428539229403455072352 : Int) * 19186978058940760320305903558115457317519103978816622139309701197412097653985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082F04LogY ^ 2) * q11EdgeS001G005082F04LogH3)) = q11EdgeS001G005082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F04LogY ^ 2) 2 3 q11EdgeS001G005082F04LogH3 q11EdgeS001G005082F04LogH2 q11EdgeS001G005082F04LogH3_exact hBridge32
theorem q11EdgeS001G005082F04LogH1_exact : hsum (q11EdgeS001G005082F04LogY ^ 2) 1 5 = q11EdgeS001G005082F04LogH1 := by
  have hBridge1 : q11EdgeS001G005082F04LogY = N3.frac (-280688884241) (1918334371311) := rfl
  have hInt2 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280688884241 : Int) * (-280688884241 : Int) * (3680006760153169619858721 : Int) = (78786249736457498146081 : Int) * 1918334371311 * 1918334371311 := rfl
  have hBridge6 : (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) = N3.frac (78786249736457498146081) (3680006760153169619858721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F04LogY ^ 2) = (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) := pow_two q11EdgeS001G005082F04LogY
  have hBridge8 : (q11EdgeS001G005082F04LogY ^ 2) = N3.frac (78786249736457498146081) (3680006760153169619858721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F04LogH1 = N3.frac (23843105391958336733283020383349359828147018386067593100005740314916829371224578230023112412801136907) (70608208963812538553791067149356177643422463835851693077839410711795034307946561644194590191242653185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F04LogH2 = N3.frac (3897072628551320640181606272206094268867749023873551142428539229403455072352) (19186978058940760320305903558115457317519103978816622139309701197412097653985) := rfl
  have hInt19 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19186978058940760320305903558115457317519103978816622139309701197412097653985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70608208963812538553791067149356177643422463835851693077839410711795034307946561644194590191242653185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78786249736457498146081 : Int) * (3897072628551320640181606272206094268867749023873551142428539229403455072352 : Int) * (70608208963812538553791067149356177643422463835851693077839410711795034307946561644194590191242653185 : Int) = (307035737354157215352664666897300613672863774117028740725936744318484601909057681958249015720252512 : Int) * 3680006760153169619858721 * 19186978058940760320305903558115457317519103978816622139309701197412097653985 := rfl
  have hBridge23 : ((q11EdgeS001G005082F04LogY ^ 2) * q11EdgeS001G005082F04LogH2) = N3.frac (307035737354157215352664666897300613672863774117028740725936744318484601909057681958249015720252512) (70608208963812538553791067149356177643422463835851693077839410711795034307946561644194590191242653185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70608208963812538553791067149356177643422463835851693077839410711795034307946561644194590191242653185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70608208963812538553791067149356177643422463835851693077839410711795034307946561644194590191242653185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70608208963812538553791067149356177643422463835851693077839410711795034307946561644194590191242653185 + (307035737354157215352664666897300613672863774117028740725936744318484601909057681958249015720252512 : Int) * 3) * (70608208963812538553791067149356177643422463835851693077839410711795034307946561644194590191242653185 : Int) = (23843105391958336733283020383349359828147018386067593100005740314916829371224578230023112412801136907 : Int) * 3 * 70608208963812538553791067149356177643422463835851693077839410711795034307946561644194590191242653185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082F04LogY ^ 2) * q11EdgeS001G005082F04LogH2)) = N3.frac (23843105391958336733283020383349359828147018386067593100005740314916829371224578230023112412801136907) (70608208963812538553791067149356177643422463835851693077839410711795034307946561644194590191242653185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70608208963812538553791067149356177643422463835851693077839410711795034307946561644194590191242653185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70608208963812538553791067149356177643422463835851693077839410711795034307946561644194590191242653185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23843105391958336733283020383349359828147018386067593100005740314916829371224578230023112412801136907 : Int) * 70608208963812538553791067149356177643422463835851693077839410711795034307946561644194590191242653185 = (23843105391958336733283020383349359828147018386067593100005740314916829371224578230023112412801136907 : Int) * 70608208963812538553791067149356177643422463835851693077839410711795034307946561644194590191242653185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082F04LogY ^ 2) * q11EdgeS001G005082F04LogH2)) = q11EdgeS001G005082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F04LogY ^ 2) 1 4 q11EdgeS001G005082F04LogH2 q11EdgeS001G005082F04LogH1 q11EdgeS001G005082F04LogH2_exact hBridge32
theorem q11EdgeS001G005082F04LogH0_exact : hsum (q11EdgeS001G005082F04LogY ^ 2) 0 6 = q11EdgeS001G005082F04LogH0 := by
  have hBridge1 : q11EdgeS001G005082F04LogY = N3.frac (-280688884241) (1918334371311) := rfl
  have hInt2 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280688884241 : Int) * (-280688884241 : Int) * (3680006760153169619858721 : Int) = (78786249736457498146081 : Int) * 1918334371311 * 1918334371311 := rfl
  have hBridge6 : (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) = N3.frac (78786249736457498146081) (3680006760153169619858721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F04LogY ^ 2) = (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) := pow_two q11EdgeS001G005082F04LogY
  have hBridge8 : (q11EdgeS001G005082F04LogY ^ 2) = N3.frac (78786249736457498146081) (3680006760153169619858721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F04LogH0 = N3.frac (261717195165041275637093307165558129479026032749022604238436917974693946699815901229395165475634023446215994193968750467187852) (259838686309137769776604053864565719055875857250291383747810301550646139601080769386276253834558134824253727608509668900676385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F04LogH1 = N3.frac (23843105391958336733283020383349359828147018386067593100005740314916829371224578230023112412801136907) (70608208963812538553791067149356177643422463835851693077839410711795034307946561644194590191242653185) := rfl
  have hInt19 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70608208963812538553791067149356177643422463835851693077839410711795034307946561644194590191242653185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259838686309137769776604053864565719055875857250291383747810301550646139601080769386276253834558134824253727608509668900676385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78786249736457498146081 : Int) * (23843105391958336733283020383349359828147018386067593100005740314916829371224578230023112412801136907 : Int) * (259838686309137769776604053864565719055875857250291383747810301550646139601080769386276253834558134824253727608509668900676385 : Int) = (1878508855903505860489253300992410423150175498731220490626616424047807098735131843118911641075888621962266585459081566511467 : Int) * 3680006760153169619858721 * 70608208963812538553791067149356177643422463835851693077839410711795034307946561644194590191242653185 := rfl
  have hBridge23 : ((q11EdgeS001G005082F04LogY ^ 2) * q11EdgeS001G005082F04LogH1) = N3.frac (1878508855903505860489253300992410423150175498731220490626616424047807098735131843118911641075888621962266585459081566511467) (259838686309137769776604053864565719055875857250291383747810301550646139601080769386276253834558134824253727608509668900676385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (259838686309137769776604053864565719055875857250291383747810301550646139601080769386276253834558134824253727608509668900676385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (259838686309137769776604053864565719055875857250291383747810301550646139601080769386276253834558134824253727608509668900676385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 259838686309137769776604053864565719055875857250291383747810301550646139601080769386276253834558134824253727608509668900676385 + (1878508855903505860489253300992410423150175498731220490626616424047807098735131843118911641075888621962266585459081566511467 : Int) * 1) * (259838686309137769776604053864565719055875857250291383747810301550646139601080769386276253834558134824253727608509668900676385 : Int) = (261717195165041275637093307165558129479026032749022604238436917974693946699815901229395165475634023446215994193968750467187852 : Int) * 1 * 259838686309137769776604053864565719055875857250291383747810301550646139601080769386276253834558134824253727608509668900676385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082F04LogY ^ 2) * q11EdgeS001G005082F04LogH1)) = N3.frac (261717195165041275637093307165558129479026032749022604238436917974693946699815901229395165475634023446215994193968750467187852) (259838686309137769776604053864565719055875857250291383747810301550646139601080769386276253834558134824253727608509668900676385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (259838686309137769776604053864565719055875857250291383747810301550646139601080769386276253834558134824253727608509668900676385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (259838686309137769776604053864565719055875857250291383747810301550646139601080769386276253834558134824253727608509668900676385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (261717195165041275637093307165558129479026032749022604238436917974693946699815901229395165475634023446215994193968750467187852 : Int) * 259838686309137769776604053864565719055875857250291383747810301550646139601080769386276253834558134824253727608509668900676385 = (261717195165041275637093307165558129479026032749022604238436917974693946699815901229395165475634023446215994193968750467187852 : Int) * 259838686309137769776604053864565719055875857250291383747810301550646139601080769386276253834558134824253727608509668900676385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082F04LogY ^ 2) * q11EdgeS001G005082F04LogH1)) = q11EdgeS001G005082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F04LogY ^ 2) 0 5 q11EdgeS001G005082F04LogH1 q11EdgeS001G005082F04LogH0 q11EdgeS001G005082F04LogH1_exact hBridge32
theorem q11EdgeS001G005082F04LogP0_exact : (q11EdgeS001G005082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G005082F04LogP0 := by
  have hBridge1 : q11EdgeS001G005082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G005082F04LogP1_exact : (q11EdgeS001G005082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G005082F04LogP1 := by
  have hBridge1 : q11EdgeS001G005082F04LogP1 = N3.frac (78786249736457498146081) (3680006760153169619858721) := rfl
  have hBridge2 : q11EdgeS001G005082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082F04LogY = N3.frac (-280688884241) (1918334371311) := rfl
  have hInt4 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280688884241 : Int) * (-280688884241 : Int) * (3680006760153169619858721 : Int) = (78786249736457498146081 : Int) * 1918334371311 * 1918334371311 := rfl
  have hBridge8 : (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) = N3.frac (78786249736457498146081) (3680006760153169619858721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F04LogY ^ 2) = (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) := pow_two q11EdgeS001G005082F04LogY
  have hBridge10 : (q11EdgeS001G005082F04LogY ^ 2) = N3.frac (78786249736457498146081) (3680006760153169619858721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78786249736457498146081 : Int) * (3680006760153169619858721 : Int) = (78786249736457498146081 : Int) * 1 * 3680006760153169619858721 := rfl
  have hBridge15 : (q11EdgeS001G005082F04LogP0 * (q11EdgeS001G005082F04LogY ^ 2)) = N3.frac (78786249736457498146081) (3680006760153169619858721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78786249736457498146081 : Int) * 3680006760153169619858721 = (78786249736457498146081 : Int) * 3680006760153169619858721 := rfl
  have hBridge19 : (q11EdgeS001G005082F04LogP0 * (q11EdgeS001G005082F04LogY ^ 2)) = q11EdgeS001G005082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F04LogY ^ 2) 0 q11EdgeS001G005082F04LogP0 q11EdgeS001G005082F04LogP1 q11EdgeS001G005082F04LogP0_exact hBridge19
theorem q11EdgeS001G005082F04LogP2_exact : (q11EdgeS001G005082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G005082F04LogP2 := by
  have hBridge1 : q11EdgeS001G005082F04LogP2 = N3.frac (6207273147535449196077998655922899552015658561) (13542449754773028073036907982355585098531999755841) := rfl
  have hBridge2 : q11EdgeS001G005082F04LogP1 = N3.frac (78786249736457498146081) (3680006760153169619858721) := rfl
  have hBridge3 : q11EdgeS001G005082F04LogY = N3.frac (-280688884241) (1918334371311) := rfl
  have hInt4 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280688884241 : Int) * (-280688884241 : Int) * (3680006760153169619858721 : Int) = (78786249736457498146081 : Int) * 1918334371311 * 1918334371311 := rfl
  have hBridge8 : (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) = N3.frac (78786249736457498146081) (3680006760153169619858721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F04LogY ^ 2) = (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) := pow_two q11EdgeS001G005082F04LogY
  have hBridge10 : (q11EdgeS001G005082F04LogY ^ 2) = N3.frac (78786249736457498146081) (3680006760153169619858721) := hBridge9.trans hBridge8
  have hInt11 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13542449754773028073036907982355585098531999755841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78786249736457498146081 : Int) * (78786249736457498146081 : Int) * (13542449754773028073036907982355585098531999755841 : Int) = (6207273147535449196077998655922899552015658561 : Int) * 3680006760153169619858721 * 3680006760153169619858721 := rfl
  have hBridge15 : (q11EdgeS001G005082F04LogP1 * (q11EdgeS001G005082F04LogY ^ 2)) = N3.frac (6207273147535449196077998655922899552015658561) (13542449754773028073036907982355585098531999755841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13542449754773028073036907982355585098531999755841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13542449754773028073036907982355585098531999755841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6207273147535449196077998655922899552015658561 : Int) * 13542449754773028073036907982355585098531999755841 = (6207273147535449196077998655922899552015658561 : Int) * 13542449754773028073036907982355585098531999755841 := rfl
  have hBridge19 : (q11EdgeS001G005082F04LogP1 * (q11EdgeS001G005082F04LogY ^ 2)) = q11EdgeS001G005082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F04LogY ^ 2) 1 q11EdgeS001G005082F04LogP1 q11EdgeS001G005082F04LogP2 q11EdgeS001G005082F04LogP1_exact hBridge19
theorem q11EdgeS001G005082F04LogP3_exact : (q11EdgeS001G005082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G005082F04LogP3 := by
  have hBridge1 : q11EdgeS001G005082F04LogP3 = N3.frac (489047772384134489232357475442047145907705733924573539114339796249441) (49836306646599377455340009241858330694854815529393823738466756356914539361) := rfl
  have hBridge2 : q11EdgeS001G005082F04LogP2 = N3.frac (6207273147535449196077998655922899552015658561) (13542449754773028073036907982355585098531999755841) := rfl
  have hBridge3 : q11EdgeS001G005082F04LogY = N3.frac (-280688884241) (1918334371311) := rfl
  have hInt4 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280688884241 : Int) * (-280688884241 : Int) * (3680006760153169619858721 : Int) = (78786249736457498146081 : Int) * 1918334371311 * 1918334371311 := rfl
  have hBridge8 : (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) = N3.frac (78786249736457498146081) (3680006760153169619858721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F04LogY ^ 2) = (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) := pow_two q11EdgeS001G005082F04LogY
  have hBridge10 : (q11EdgeS001G005082F04LogY ^ 2) = N3.frac (78786249736457498146081) (3680006760153169619858721) := hBridge9.trans hBridge8
  have hInt11 : (13542449754773028073036907982355585098531999755841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49836306646599377455340009241858330694854815529393823738466756356914539361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6207273147535449196077998655922899552015658561 : Int) * (78786249736457498146081 : Int) * (49836306646599377455340009241858330694854815529393823738466756356914539361 : Int) = (489047772384134489232357475442047145907705733924573539114339796249441 : Int) * 13542449754773028073036907982355585098531999755841 * 3680006760153169619858721 := rfl
  have hBridge15 : (q11EdgeS001G005082F04LogP2 * (q11EdgeS001G005082F04LogY ^ 2)) = N3.frac (489047772384134489232357475442047145907705733924573539114339796249441) (49836306646599377455340009241858330694854815529393823738466756356914539361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49836306646599377455340009241858330694854815529393823738466756356914539361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49836306646599377455340009241858330694854815529393823738466756356914539361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (489047772384134489232357475442047145907705733924573539114339796249441 : Int) * 49836306646599377455340009241858330694854815529393823738466756356914539361 = (489047772384134489232357475442047145907705733924573539114339796249441 : Int) * 49836306646599377455340009241858330694854815529393823738466756356914539361 := rfl
  have hBridge19 : (q11EdgeS001G005082F04LogP2 * (q11EdgeS001G005082F04LogY ^ 2)) = q11EdgeS001G005082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F04LogY ^ 2) 2 q11EdgeS001G005082F04LogP2 q11EdgeS001G005082F04LogP3 q11EdgeS001G005082F04LogP2_exact hBridge19
theorem q11EdgeS001G005082F04LogP4_exact : (q11EdgeS001G005082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G005082F04LogP4 := by
  have hBridge1 : q11EdgeS001G005082F04LogP4 = N3.frac (38530239928114642442082103390405188834422332414988790919162325308505174171863974534532590721) (183397945360552048191665109478847214658240165807406995007375092757909180020640419855050883613617281) := rfl
  have hBridge2 : q11EdgeS001G005082F04LogP3 = N3.frac (489047772384134489232357475442047145907705733924573539114339796249441) (49836306646599377455340009241858330694854815529393823738466756356914539361) := rfl
  have hBridge3 : q11EdgeS001G005082F04LogY = N3.frac (-280688884241) (1918334371311) := rfl
  have hInt4 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280688884241 : Int) * (-280688884241 : Int) * (3680006760153169619858721 : Int) = (78786249736457498146081 : Int) * 1918334371311 * 1918334371311 := rfl
  have hBridge8 : (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) = N3.frac (78786249736457498146081) (3680006760153169619858721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F04LogY ^ 2) = (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) := pow_two q11EdgeS001G005082F04LogY
  have hBridge10 : (q11EdgeS001G005082F04LogY ^ 2) = N3.frac (78786249736457498146081) (3680006760153169619858721) := hBridge9.trans hBridge8
  have hInt11 : (49836306646599377455340009241858330694854815529393823738466756356914539361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183397945360552048191665109478847214658240165807406995007375092757909180020640419855050883613617281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (489047772384134489232357475442047145907705733924573539114339796249441 : Int) * (78786249736457498146081 : Int) * (183397945360552048191665109478847214658240165807406995007375092757909180020640419855050883613617281 : Int) = (38530239928114642442082103390405188834422332414988790919162325308505174171863974534532590721 : Int) * 49836306646599377455340009241858330694854815529393823738466756356914539361 * 3680006760153169619858721 := rfl
  have hBridge15 : (q11EdgeS001G005082F04LogP3 * (q11EdgeS001G005082F04LogY ^ 2)) = N3.frac (38530239928114642442082103390405188834422332414988790919162325308505174171863974534532590721) (183397945360552048191665109478847214658240165807406995007375092757909180020640419855050883613617281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183397945360552048191665109478847214658240165807406995007375092757909180020640419855050883613617281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183397945360552048191665109478847214658240165807406995007375092757909180020640419855050883613617281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38530239928114642442082103390405188834422332414988790919162325308505174171863974534532590721 : Int) * 183397945360552048191665109478847214658240165807406995007375092757909180020640419855050883613617281 = (38530239928114642442082103390405188834422332414988790919162325308505174171863974534532590721 : Int) * 183397945360552048191665109478847214658240165807406995007375092757909180020640419855050883613617281 := rfl
  have hBridge19 : (q11EdgeS001G005082F04LogP3 * (q11EdgeS001G005082F04LogY ^ 2)) = q11EdgeS001G005082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F04LogY ^ 2) 3 q11EdgeS001G005082F04LogP3 q11EdgeS001G005082F04LogP4 q11EdgeS001G005082F04LogP3_exact hBridge19
theorem q11EdgeS001G005082F04LogP5_exact : (q11EdgeS001G005082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G005082F04LogP5 := by
  have hBridge1 : q11EdgeS001G005082F04LogP5 = N3.frac (3035653105382066420415394085159518274457735973398065809354253233060274388918794225864252821397443154824731443114401) (674905678725033168250919620427443426119158070779977620124182601430249713249560439964353906063787363179879811970154984157601) := rfl
  have hBridge2 : q11EdgeS001G005082F04LogP4 = N3.frac (38530239928114642442082103390405188834422332414988790919162325308505174171863974534532590721) (183397945360552048191665109478847214658240165807406995007375092757909180020640419855050883613617281) := rfl
  have hBridge3 : q11EdgeS001G005082F04LogY = N3.frac (-280688884241) (1918334371311) := rfl
  have hInt4 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280688884241 : Int) * (-280688884241 : Int) * (3680006760153169619858721 : Int) = (78786249736457498146081 : Int) * 1918334371311 * 1918334371311 := rfl
  have hBridge8 : (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) = N3.frac (78786249736457498146081) (3680006760153169619858721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F04LogY ^ 2) = (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) := pow_two q11EdgeS001G005082F04LogY
  have hBridge10 : (q11EdgeS001G005082F04LogY ^ 2) = N3.frac (78786249736457498146081) (3680006760153169619858721) := hBridge9.trans hBridge8
  have hInt11 : (183397945360552048191665109478847214658240165807406995007375092757909180020640419855050883613617281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (674905678725033168250919620427443426119158070779977620124182601430249713249560439964353906063787363179879811970154984157601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38530239928114642442082103390405188834422332414988790919162325308505174171863974534532590721 : Int) * (78786249736457498146081 : Int) * (674905678725033168250919620427443426119158070779977620124182601430249713249560439964353906063787363179879811970154984157601 : Int) = (3035653105382066420415394085159518274457735973398065809354253233060274388918794225864252821397443154824731443114401 : Int) * 183397945360552048191665109478847214658240165807406995007375092757909180020640419855050883613617281 * 3680006760153169619858721 := rfl
  have hBridge15 : (q11EdgeS001G005082F04LogP4 * (q11EdgeS001G005082F04LogY ^ 2)) = N3.frac (3035653105382066420415394085159518274457735973398065809354253233060274388918794225864252821397443154824731443114401) (674905678725033168250919620427443426119158070779977620124182601430249713249560439964353906063787363179879811970154984157601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (674905678725033168250919620427443426119158070779977620124182601430249713249560439964353906063787363179879811970154984157601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (674905678725033168250919620427443426119158070779977620124182601430249713249560439964353906063787363179879811970154984157601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3035653105382066420415394085159518274457735973398065809354253233060274388918794225864252821397443154824731443114401 : Int) * 674905678725033168250919620427443426119158070779977620124182601430249713249560439964353906063787363179879811970154984157601 = (3035653105382066420415394085159518274457735973398065809354253233060274388918794225864252821397443154824731443114401 : Int) * 674905678725033168250919620427443426119158070779977620124182601430249713249560439964353906063787363179879811970154984157601 := rfl
  have hBridge19 : (q11EdgeS001G005082F04LogP4 * (q11EdgeS001G005082F04LogY ^ 2)) = q11EdgeS001G005082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F04LogY ^ 2) 4 q11EdgeS001G005082F04LogP4 q11EdgeS001G005082F04LogP5 q11EdgeS001G005082F04LogP4_exact hBridge19
theorem q11EdgeS001G005082F04LogP6_exact : (q11EdgeS001G005082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G005082F04LogP6 := by
  have hBridge1 : q11EdgeS001G005082F04LogP6 = N3.frac (239167723673884216362444133162759904892756469023006519738565357155282993187938188853995326750052384153644608637348773289761682170292812481) (2483657460173885286638406994873421359570156340074676851328317755338905556924602397433476421865330739644114854721977627510114435691954239274818288321) := rfl
  have hBridge2 : q11EdgeS001G005082F04LogP5 = N3.frac (3035653105382066420415394085159518274457735973398065809354253233060274388918794225864252821397443154824731443114401) (674905678725033168250919620427443426119158070779977620124182601430249713249560439964353906063787363179879811970154984157601) := rfl
  have hBridge3 : q11EdgeS001G005082F04LogY = N3.frac (-280688884241) (1918334371311) := rfl
  have hInt4 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280688884241 : Int) * (-280688884241 : Int) * (3680006760153169619858721 : Int) = (78786249736457498146081 : Int) * 1918334371311 * 1918334371311 := rfl
  have hBridge8 : (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) = N3.frac (78786249736457498146081) (3680006760153169619858721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F04LogY ^ 2) = (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) := pow_two q11EdgeS001G005082F04LogY
  have hBridge10 : (q11EdgeS001G005082F04LogY ^ 2) = N3.frac (78786249736457498146081) (3680006760153169619858721) := hBridge9.trans hBridge8
  have hInt11 : (674905678725033168250919620427443426119158070779977620124182601430249713249560439964353906063787363179879811970154984157601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2483657460173885286638406994873421359570156340074676851328317755338905556924602397433476421865330739644114854721977627510114435691954239274818288321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3035653105382066420415394085159518274457735973398065809354253233060274388918794225864252821397443154824731443114401 : Int) * (78786249736457498146081 : Int) * (2483657460173885286638406994873421359570156340074676851328317755338905556924602397433476421865330739644114854721977627510114435691954239274818288321 : Int) = (239167723673884216362444133162759904892756469023006519738565357155282993187938188853995326750052384153644608637348773289761682170292812481 : Int) * 674905678725033168250919620427443426119158070779977620124182601430249713249560439964353906063787363179879811970154984157601 * 3680006760153169619858721 := rfl
  have hBridge15 : (q11EdgeS001G005082F04LogP5 * (q11EdgeS001G005082F04LogY ^ 2)) = N3.frac (239167723673884216362444133162759904892756469023006519738565357155282993187938188853995326750052384153644608637348773289761682170292812481) (2483657460173885286638406994873421359570156340074676851328317755338905556924602397433476421865330739644114854721977627510114435691954239274818288321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2483657460173885286638406994873421359570156340074676851328317755338905556924602397433476421865330739644114854721977627510114435691954239274818288321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2483657460173885286638406994873421359570156340074676851328317755338905556924602397433476421865330739644114854721977627510114435691954239274818288321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (239167723673884216362444133162759904892756469023006519738565357155282993187938188853995326750052384153644608637348773289761682170292812481 : Int) * 2483657460173885286638406994873421359570156340074676851328317755338905556924602397433476421865330739644114854721977627510114435691954239274818288321 = (239167723673884216362444133162759904892756469023006519738565357155282993187938188853995326750052384153644608637348773289761682170292812481 : Int) * 2483657460173885286638406994873421359570156340074676851328317755338905556924602397433476421865330739644114854721977627510114435691954239274818288321 := rfl
  have hBridge19 : (q11EdgeS001G005082F04LogP5 * (q11EdgeS001G005082F04LogY ^ 2)) = q11EdgeS001G005082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F04LogY ^ 2) 5 q11EdgeS001G005082F04LogP5 q11EdgeS001G005082F04LogP6 q11EdgeS001G005082F04LogP5_exact hBridge19
def q11EdgeS001G005082F04LogPositive : QI := ⟨((4248655127311 : Rat) / 1099511627776), ((4248655127377 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G005082F04LogPositive_exact : logPos q11EdgeS001G005082F04LogArgument q11EdgeS001G005082F04LogK = q11EdgeS001G005082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G005082F04LogArgument q11EdgeS001G005082F04LogK q11EdgeS001G005082F04LogDown q11EdgeS001G005082F04LogUp q11EdgeS001G005082F04LogY q11EdgeS001G005082F04LogH0 q11EdgeS001G005082F04LogP6 q11EdgeS001G005082F04LogPositive
    q11EdgeS001G005082F04LogDown_exact q11EdgeS001G005082F04LogUp_exact q11EdgeS001G005082F04LogY_exact q11EdgeS001G005082F04LogH0_exact q11EdgeS001G005082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F04LogDown = N3.frac (818822743535) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G005082F04LogUp = N3.frac (51176421471) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G005082F04LogY = N3.frac (-280688884241) (1918334371311) := rfl
  have hBridge7 : q11EdgeS001G005082F04LogH0 = N3.frac (261717195165041275637093307165558129479026032749022604238436917974693946699815901229395165475634023446215994193968750467187852) (259838686309137769776604053864565719055875857250291383747810301550646139601080769386276253834558134824253727608509668900676385) := rfl
  have hBridge8 : q11EdgeS001G005082F04LogP6 = N3.frac (239167723673884216362444133162759904892756469023006519738565357155282993187938188853995326750052384153644608637348773289761682170292812481) (2483657460173885286638406994873421359570156340074676851328317755338905556924602397433476421865330739644114854721977627510114435691954239274818288321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (818822743535 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818822743534 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G005082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918334371311 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918334371310 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280688884241 : Int) * 1 < (0 : Int) * 1918334371311 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280688884240 rfl
  have hBridge16 : q11EdgeS001G005082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G005082F04LogY) = N3.frac (280688884241) (1918334371311) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280688884241) (1918334371311))
  have hInt18 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (259838686309137769776604053864565719055875857250291383747810301550646139601080769386276253834558134824253727608509668900676385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (498457482943115946578886394586855658605096265098700902813415917798048090637468418076754432711085332573565550026618639224243801521639190735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280688884241 : Int) * (261717195165041275637093307165558129479026032749022604238436917974693946699815901229395165475634023446215994193968750467187852 : Int) * (498457482943115946578886394586855658605096265098700902813415917798048090637468418076754432711085332573565550026618639224243801521639190735 : Int) = (-73461107497559475507287056820709201627494827743715880766974976032179681372628049476188789188635278113176001083793622700255905658829440332 : Int) * 1918334371311 * 259838686309137769776604053864565719055875857250291383747810301550646139601080769386276253834558134824253727608509668900676385 := rfl
  have hBridge22 : (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogH0) = N3.frac (-73461107497559475507287056820709201627494827743715880766974976032179681372628049476188789188635278113176001083793622700255905658829440332) (498457482943115946578886394586855658605096265098700902813415917798048090637468418076754432711085332573565550026618639224243801521639190735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (498457482943115946578886394586855658605096265098700902813415917798048090637468418076754432711085332573565550026618639224243801521639190735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (498457482943115946578886394586855658605096265098700902813415917798048090637468418076754432711085332573565550026618639224243801521639190735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-73461107497559475507287056820709201627494827743715880766974976032179681372628049476188789188635278113176001083793622700255905658829440332 : Int) * (498457482943115946578886394586855658605096265098700902813415917798048090637468418076754432711085332573565550026618639224243801521639190735 : Int) = (-146922214995118951014574113641418403254989655487431761533949952064359362745256098952377578377270556226352002167587245400511811317658880664 : Int) * 1 * 498457482943115946578886394586855658605096265098700902813415917798048090637468418076754432711085332573565550026618639224243801521639190735 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogH0)) = N3.frac (-146922214995118951014574113641418403254989655487431761533949952064359362745256098952377578377270556226352002167587245400511811317658880664) (498457482943115946578886394586855658605096265098700902813415917798048090637468418076754432711085332573565550026618639224243801521639190735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2483657460173885286638406994873421359570156340074676851328317755338905556924602397433476421865330739644114854721977627510114435691954239274818288321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4764485472414545252083721511097049563834614735835135932384393456439298105281761462709191351684171058342275693714161051764222714286790574860239805680030668758831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280688884241 : Int) * (239167723673884216362444133162759904892756469023006519738565357155282993187938188853995326750052384153644608637348773289761682170292812481 : Int) * (4764485472414545252083721511097049563834614735835135932384393456439298105281761462709191351684171058342275693714161051764222714286790574860239805680030668758831 : Int) = (67131721504482362041395079393151504156519090053002579384686453117972049136525173848702290720500424396388414312062538575073269557174752891553729011921 : Int) * 1918334371311 * 2483657460173885286638406994873421359570156340074676851328317755338905556924602397433476421865330739644114854721977627510114435691954239274818288321 := rfl
  have hBridge32 : ((-q11EdgeS001G005082F04LogY) * q11EdgeS001G005082F04LogP6) = N3.frac (67131721504482362041395079393151504156519090053002579384686453117972049136525173848702290720500424396388414312062538575073269557174752891553729011921) (4764485472414545252083721511097049563834614735835135932384393456439298105281761462709191351684171058342275693714161051764222714286790574860239805680030668758831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918334371311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280688884241 : Int) * (-280688884241 : Int) * (3680006760153169619858721 : Int) = (78786249736457498146081 : Int) * 1918334371311 * 1918334371311 := rfl
  have hBridge37 : (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) = N3.frac (78786249736457498146081) (3680006760153169619858721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G005082F04LogY ^ 2) = (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogY) := pow_two q11EdgeS001G005082F04LogY
  have hBridge39 : (q11EdgeS001G005082F04LogY ^ 2) = N3.frac (78786249736457498146081) (3680006760153169619858721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3680006760153169619858721 - (78786249736457498146081 : Int) * 1) * (3680006760153169619858721 : Int) = (3601220510416712121712640 : Int) * 1 * 3680006760153169619858721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G005082F04LogY ^ 2)) = N3.frac (3601220510416712121712640) (3680006760153169619858721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4764485472414545252083721511097049563834614735835135932384393456439298105281761462709191351684171058342275693714161051764222714286790574860239805680030668758831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3680006760153169619858721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4662481327650487234879786821398779651050752729491940904296061912339575188861634365777671468030493449177926677042178778732433455741127788843206161387756757975040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3601220510416712121712640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (67131721504482362041395079393151504156519090053002579384686453117972049136525173848702290720500424396388414312062538575073269557174752891553729011921 : Int) * 3680006760153169619858721 * (4662481327650487234879786821398779651050752729491940904296061912339575188861634365777671468030493449177926677042178778732433455741127788843206161387756757975040 : Int) = (67131721504482362041395079393151504156519090053002579384686453117972049136525173848702290720500424396388414312062538575073269557174752891553729011921 : Int) * 4764485472414545252083721511097049563834614735835135932384393456439298105281761462709191351684171058342275693714161051764222714286790574860239805680030668758831 * (3601220510416712121712640 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G005082F04LogY) * q11EdgeS001G005082F04LogP6) / ((1 : Rat) - (q11EdgeS001G005082F04LogY ^ 2))) = N3.frac (67131721504482362041395079393151504156519090053002579384686453117972049136525173848702290720500424396388414312062538575073269557174752891553729011921) (4662481327650487234879786821398779651050752729491940904296061912339575188861634365777671468030493449177926677042178778732433455741127788843206161387756757975040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4662481327650487234879786821398779651050752729491940904296061912339575188861634365777671468030493449177926677042178778732433455741127788843206161387756757975040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2331240663825243617439893410699389825525376364745970452148030956169787594430817182888835734015246724588963338521089389366216727870563894421603080693878378987520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (67131721504482362041395079393151504156519090053002579384686453117972049136525173848702290720500424396388414312062538575073269557174752891553729011921 : Int) * (2331240663825243617439893410699389825525376364745970452148030956169787594430817182888835734015246724588963338521089389366216727870563894421603080693878378987520 : Int) = (67131721504482362041395079393151504156519090053002579384686453117972049136525173848702290720500424396388414312062538575073269557174752891553729011921 : Int) * 1 * 4662481327650487234879786821398779651050752729491940904296061912339575188861634365777671468030493449177926677042178778732433455741127788843206161387756757975040 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G005082F04LogY) * q11EdgeS001G005082F04LogP6) / ((1 : Rat) - (q11EdgeS001G005082F04LogY ^ 2)))) = N3.frac (67131721504482362041395079393151504156519090053002579384686453117972049136525173848702290720500424396388414312062538575073269557174752891553729011921) (2331240663825243617439893410699389825525376364745970452148030956169787594430817182888835734015246724588963338521089389366216727870563894421603080693878378987520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G005082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G005082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G005082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G005082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((51176421471 : Int) * 1099511627776 - (818822743535 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G005082F04LogUp - q11EdgeS001G005082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818822743535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (818822743535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (818822743535 : Int) = (1 : Int) * 1099511627776 * (818822743535 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G005082F04LogUp - q11EdgeS001G005082F04LogDown) / q11EdgeS001G005082F04LogDown) = N3.frac (1) (818822743535) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (498457482943115946578886394586855658605096265098700902813415917798048090637468418076754432711085332573565550026618639224243801521639190735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2331240663825243617439893410699389825525376364745970452148030956169787594430817182888835734015246724588963338521089389366216727870563894421603080693878378987520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (179505531114543758542871792623853016565453980085439724815398383625073644771172923082440351519173997793350177066123882981198688046033419870463437213428635182039040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-146922214995118951014574113641418403254989655487431761533949952064359362745256098952377578377270556226352002167587245400511811317658880664 : Int) * 2331240663825243617439893410699389825525376364745970452148030956169787594430817182888835734015246724588963338521089389366216727870563894421603080693878378987520 - (67131721504482362041395079393151504156519090053002579384686453117972049136525173848702290720500424396388414312062538575073269557174752891553729011921 : Int) * 498457482943115946578886394586855658605096265098700902813415917798048090637468418076754432711085332573565550026618639224243801521639190735) * (179505531114543758542871792623853016565453980085439724815398383625073644771172923082440351519173997793350177066123882981198688046033419870463437213428635182039040 : Int) = (-52909929412796760977915769575112080048428275799393346026916442109203821460172625897994514032927045379209086860140971247601382342531384973181795249989412439957213 : Int) * 498457482943115946578886394586855658605096265098700902813415917798048090637468418076754432711085332573565550026618639224243801521639190735 * 2331240663825243617439893410699389825525376364745970452148030956169787594430817182888835734015246724588963338521089389366216727870563894421603080693878378987520 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082F04LogY) * q11EdgeS001G005082F04LogP6) / ((1 : Rat) - (q11EdgeS001G005082F04LogY ^ 2))))) = N3.frac (-52909929412796760977915769575112080048428275799393346026916442109203821460172625897994514032927045379209086860140971247601382342531384973181795249989412439957213) (179505531114543758542871792623853016565453980085439724815398383625073644771172923082440351519173997793350177066123882981198688046033419870463437213428635182039040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G005082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (179505531114543758542871792623853016565453980085439724815398383625073644771172923082440351519173997793350177066123882981198688046033419870463437213428635182039040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17118981467680335859572581541428853661103628166717503053226316797740330197446148212665591384808921603522317606556309030647152714351026522680610390990127104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-52909929412796760977915769575112080048428275799393346026916442109203821460172625897994514032927045379209086860140971247601382342531384973181795249989412439957213 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 179505531114543758542871792623853016565453980085439724815398383625073644771172923082440351519173997793350177066123882981198688046033419870463437213428635182039040) * (17118981467680335859572581541428853661103628166717503053226316797740330197446148212665591384808921603522317606556309030647152714351026522680610390990127104000000000000000000000 : Int) = (66149958353898286754380792413134187015127850382750569623927520356944418934151657534460669371974412327252681948768208274911942390335089175183128367320751158148724243371236252083 : Int) * 179505531114543758542871792623853016565453980085439724815398383625073644771172923082440351519173997793350177066123882981198688046033419870463437213428635182039040 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082F04LogY) * q11EdgeS001G005082F04LogP6) / ((1 : Rat) - (q11EdgeS001G005082F04LogY ^ 2))))) + ((q11EdgeS001G005082F04LogK : Rat) * L2.lo)) = N3.frac (66149958353898286754380792413134187015127850382750569623927520356944418934151657534460669371974412327252681948768208274911942390335089175183128367320751158148724243371236252083) (17118981467680335859572581541428853661103628166717503053226316797740330197446148212665591384808921603522317606556309030647152714351026522680610390990127104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (498457482943115946578886394586855658605096265098700902813415917798048090637468418076754432711085332573565550026618639224243801521639190735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2331240663825243617439893410699389825525376364745970452148030956169787594430817182888835734015246724588963338521089389366216727870563894421603080693878378987520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (59835177038181252847623930874617672188484660028479908271799461208357881590390974360813450506391332597783392355374627660399562682011139956821145737809545060679680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-146922214995118951014574113641418403254989655487431761533949952064359362745256098952377578377270556226352002167587245400511811317658880664 : Int) * 2331240663825243617439893410699389825525376364745970452148030956169787594430817182888835734015246724588963338521089389366216727870563894421603080693878378987520 + (67131721504482362041395079393151504156519090053002579384686453117972049136525173848702290720500424396388414312062538575073269557174752891553729011921 : Int) * 498457482943115946578886394586855658605096265098700902813415917798048090637468418076754432711085332573565550026618639224243801521639190735) * (59835177038181252847623930874617672188484660028479908271799461208357881590390974360813450506391332597783392355374627660399562682011139956821145737809545060679680 : Int) = (-17636643134152825288741828606912412607294314719763135386251348294654035893334976776989879086742297536084007167699051814514583800656700487125627768230046057373793 : Int) * 498457482943115946578886394586855658605096265098700902813415917798048090637468418076754432711085332573565550026618639224243801521639190735 * 2331240663825243617439893410699389825525376364745970452148030956169787594430817182888835734015246724588963338521089389366216727870563894421603080693878378987520 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082F04LogY) * q11EdgeS001G005082F04LogP6) / ((1 : Rat) - (q11EdgeS001G005082F04LogY ^ 2))))) = N3.frac (-17636643134152825288741828606912412607294314719763135386251348294654035893334976776989879086742297536084007167699051814514583800656700487125627768230046057373793) (59835177038181252847623930874617672188484660028479908271799461208357881590390974360813450506391332597783392355374627660399562682011139956821145737809545060679680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (59835177038181252847623930874617672188484660028479908271799461208357881590390974360813450506391332597783392355374627660399562682011139956821145737809545060679680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818822743535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (11967035407636250569524786174923534437696932005695981654359892241671576318078194872162690101278266519556678471074925532079912536402227991364229147561909012135936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-17636643134152825288741828606912412607294314719763135386251348294654035893334976776989879086742297536084007167699051814514583800656700487125627768230046057373793 : Int) * 818822743535 + (1 : Int) * 59835177038181252847623930874617672188484660028479908271799461208357881590390974360813450506391332597783392355374627660399562682011139956821145737809545060679680) * (11967035407636250569524786174923534437696932005695981654359892241671576318078194872162690101278266519556678471074925532079912536402227991364229147561909012135936 : Int) = (-3527328626815950129789754703525510403109380983947121852290060308345331452965954265644046972392316468027009729680141046284836647594203287182625933051534673131949 : Int) * 59835177038181252847623930874617672188484660028479908271799461208357881590390974360813450506391332597783392355374627660399562682011139956821145737809545060679680 * 818822743535 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082F04LogY) * q11EdgeS001G005082F04LogP6) / ((1 : Rat) - (q11EdgeS001G005082F04LogY ^ 2))))) + ((q11EdgeS001G005082F04LogUp - q11EdgeS001G005082F04LogDown) / q11EdgeS001G005082F04LogDown)) = N3.frac (-3527328626815950129789754703525510403109380983947121852290060308345331452965954265644046972392316468027009729680141046284836647594203287182625933051534673131949) (11967035407636250569524786174923534437696932005695981654359892241671576318078194872162690101278266519556678471074925532079912536402227991364229147561909012135936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G005082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (11967035407636250569524786174923534437696932005695981654359892241671576318078194872162690101278266519556678471074925532079912536402227991364229147561909012135936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5706327155893445286524193847142951220367876055572501017742105599246776732482049404221863794936307201174105868852103010215717571450342174226870130330042368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3527328626815950129789754703525510403109380983947121852290060308345331452965954265644046972392316468027009729680141046284836647594203287182625933051534673131949 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 11967035407636250569524786174923534437696932005695981654359892241671576318078194872162690101278266519556678471074925532079912536402227991364229147561909012135936) * (5706327155893445286524193847142951220367876055572501017742105599246776732482049404221863794936307201174105868852103010215717571450342174226870130330042368000000000000000000000 : Int) = (22049986118301709758433101020268205623270409909100858347630580178024609829506740148023941033348838478784931986973114876455611633615339394661516777401283026576688300623987390319 : Int) * 11967035407636250569524786174923534437696932005695981654359892241671576318078194872162690101278266519556678471074925532079912536402227991364229147561909012135936 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082F04LogY) * q11EdgeS001G005082F04LogP6) / ((1 : Rat) - (q11EdgeS001G005082F04LogY ^ 2))))) + ((q11EdgeS001G005082F04LogUp - q11EdgeS001G005082F04LogDown) / q11EdgeS001G005082F04LogDown)) + ((q11EdgeS001G005082F04LogK : Rat) * L2.hi)) = N3.frac (22049986118301709758433101020268205623270409909100858347630580178024609829506740148023941033348838478784931986973114876455611633615339394661516777401283026576688300623987390319) (5706327155893445286524193847142951220367876055572501017742105599246776732482049404221863794936307201174105868852103010215717571450342174226870130330042368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17118981467680335859572581541428853661103628166717503053226316797740330197446148212665591384808921603522317606556309030647152714351026522680610390990127104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4248655127311 : Int) * 17118981467680335859572581541428853661103628166717503053226316797740330197446148212665591384808921603522317606556309030647152714351026522680610390990127104000000000000000000000 ≤ (66149958353898286754380792413134187015127850382750569623927520356944418934151657534460669371974412327252681948768208274911942390335089175183128367320751158148724243371236252083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7267761143259918169586174552601733660704971818479862308274175697821331814042127735680126136866158838472565572985064348550461632592324321452391409949262182861949385240800657408 rfl
  have hInt115 : (66149958353898286754380792413134187015127850382750569623927520356944418934151657534460669371974412327252681948768208274911942390335089175183128367320751158148724243371236252083 : Int) * 1099511627776 < ((4248655127311 : Int)+1) * 17118981467680335859572581541428853661103628166717503053226316797740330197446148212665591384808921603522317606556309030647152714351026522680610390990127104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9851220324420417689986406988827120000398656348237640744952141099918998383404020476985465247942762765049752033571244682096691081758702201228218981040864921138050614759199342591 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082F04LogY) * q11EdgeS001G005082F04LogP6) / ((1 : Rat) - (q11EdgeS001G005082F04LogY ^ 2))))) + ((q11EdgeS001G005082F04LogK : Rat) * L2.lo))) = N3.frac (4248655127311) 1099511627776 := root129_rdn_cert (4248655127311 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5706327155893445286524193847142951220367876055572501017742105599246776732482049404221863794936307201174105868852103010215717571450342174226870130330042368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4248655127377 : Int)-1) * 5706327155893445286524193847142951220367876055572501017742105599246776732482049404221863794936307201174105868852103010215717571450342174226870130330042368000000000000000000000 < (22049986118301709758433101020268205623270409909100858347630580178024609829506740148023941033348838478784931986973114876455611633615339394661516777401283026576688300623987390319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523008277747020055690242088091935303280192224121583568861609827291007189486961556781880636287384637518699187218116918489426368335098566422673767697755946455612041341953900543 rfl
  have hInt119 : (22049986118301709758433101020268205623270409909100858347630580178024609829506740148023941033348838478784931986973114876455611633615339394661516777401283026576688300623987390319 : Int) * 1099511627776 ≤ (4248655127377 : Int) * 5706327155893445286524193847142951220367876055572501017742105599246776732482049404221863794936307201174105868852103010215717571450342174226870130330042368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5183318878146425230833951759051015917087683831450917448880495771955769542995087847439983158648922563655406681633986091726291203115243607804196362632286421544387958658046099456 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082F04LogY) * q11EdgeS001G005082F04LogP6) / ((1 : Rat) - (q11EdgeS001G005082F04LogY ^ 2))))) + ((q11EdgeS001G005082F04LogUp - q11EdgeS001G005082F04LogDown) / q11EdgeS001G005082F04LogDown)) + ((q11EdgeS001G005082F04LogK : Rat) * L2.hi))) = N3.frac (4248655127377) 1099511627776 := root129_rup_cert (4248655127377 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G005082F04LogPositive.lo = N3.frac (4248655127311) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G005082F04LogPositive.hi = N3.frac (4248655127377) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4248655127311 : Int) * 1099511627776 = (4248655127311 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082F04LogY) * q11EdgeS001G005082F04LogP6) / ((1 : Rat) - (q11EdgeS001G005082F04LogY ^ 2))))) + ((q11EdgeS001G005082F04LogK : Rat) * L2.lo))) = q11EdgeS001G005082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4248655127377 : Int) * 1099511627776 = (4248655127377 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G005082F04LogY * q11EdgeS001G005082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082F04LogY) * q11EdgeS001G005082F04LogP6) / ((1 : Rat) - (q11EdgeS001G005082F04LogY ^ 2))))) + ((q11EdgeS001G005082F04LogUp - q11EdgeS001G005082F04LogDown) / q11EdgeS001G005082F04LogDown)) + ((q11EdgeS001G005082F04LogK : Rat) * L2.hi))) = q11EdgeS001G005082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G005082F04LogValue : QI := ⟨((4248655127311 : Rat) / 1099511627776), ((4248655127377 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G005082F04LogValue_exact : logI q11EdgeS001G005082F04LogArgument = q11EdgeS001G005082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G005082F04LogArgument q11EdgeS001G005082F04LogK q11EdgeS001G005082F04LogPositive q11EdgeS001G005082F04LogValue q11EdgeS001G005082F04LogK_exact q11EdgeS001G005082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F04LogArgument = N3.frac (1194450345953369649130013218896777128211959561) (25060980355371287241296828628707514025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25060980355371287241296828628707514025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25060980355371287241296828628707514024999999 rfl
  have hInt7 : (0 : Int) * 25060980355371287241296828628707514025000000 < (1194450345953369649130013218896777128211959561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1194450345953369649130013218896777128211959560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G005082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082F04LogPositive.lo = N3.frac (4248655127311) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G005082F04LogPositive.hi = N3.frac (4248655127377) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G005082F04LogValue.lo = N3.frac (4248655127311) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G005082F04LogValue.hi = N3.frac (4248655127377) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4248655127311 : Int) * 1099511627776 = (4248655127311 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G005082F04LogPositive.lo = q11EdgeS001G005082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4248655127377 : Int) * 1099511627776 = (4248655127377 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G005082F04LogPositive.hi = q11EdgeS001G005082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G005082F04AtanMagnitude : Rat := ((34558509079494193331581 : Rat) / 399745113650000000000)
def q11EdgeS001G005082F04AtanReduced : Rat := ((399745113650000000000 : Rat) / 34558509079494193331581)
def q11EdgeS001G005082F04AtanRatio : Rat := ((399745113650000000000 : Rat) / 34558509079494193331581)
def q11EdgeS001G005082F04AtanDown : Rat := ((12718268591 : Rat) / 1099511627776)
def q11EdgeS001G005082F04AtanUp : Rat := ((794891787 : Rat) / 68719476736)
def q11EdgeS001G005082F04AtanIndex : Nat := 0
theorem q11EdgeS001G005082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G005082F04AtanArgument = q11EdgeS001G005082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G005082F04AtanArgument = N3.frac (34558509079494193331581) (399745113650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt5 : (0 : Int) * 399745113650000000000 ≤ (34558509079494193331581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34558509079494193331581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G005082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G005082F04AtanMagnitude = N3.frac (34558509079494193331581) (399745113650000000000) := rfl
  have hInt8 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34558509079494193331581 : Int) * 399745113650000000000 = (34558509079494193331581 : Int) * 399745113650000000000 := rfl
  have hBridge11 : q11EdgeS001G005082F04AtanArgument = q11EdgeS001G005082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G005082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G005082F04AtanMagnitude = q11EdgeS001G005082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G005082F04AtanMagnitude = N3.frac (34558509079494193331581) (399745113650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt5 : (1 : Int) * 399745113650000000000 < (34558509079494193331581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34158763965844193331580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G005082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34558509079494193331581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34558509079494193331581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 399745113650000000000 * (34558509079494193331581 : Int) = (399745113650000000000 : Int) * 1 * (34558509079494193331581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G005082F04AtanMagnitude) = N3.frac (399745113650000000000) (34558509079494193331581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G005082F04AtanReduced = N3.frac (399745113650000000000) (34558509079494193331581) := rfl
  have hInt14 : (34558509079494193331581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34558509079494193331581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (399745113650000000000 : Int) * 34558509079494193331581 = (399745113650000000000 : Int) * 34558509079494193331581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G005082F04AtanMagnitude) = q11EdgeS001G005082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G005082F04AtanIndex_exact : atIdx q11EdgeS001G005082F04AtanReduced = q11EdgeS001G005082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G005082F04AtanReduced = N3.frac (399745113650000000000) (34558509079494193331581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34558509079494193331581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34558509079494193331580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (399745113650000000000 : Int) * 8 < (1 : Int) * 34558509079494193331581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31360548170294193331580 rfl
  have hBridge13 : q11EdgeS001G005082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G005082F04AtanIndex]
theorem q11EdgeS001G005082F04AtanRatio_exact : (q11EdgeS001G005082F04AtanReduced - (q11EdgeS001G005082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G005082F04AtanReduced * ((q11EdgeS001G005082F04AtanIndex : Rat) / 4)) = q11EdgeS001G005082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G005082F04AtanReduced = N3.frac (399745113650000000000) (34558509079494193331581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G005082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G005082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G005082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G005082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34558509079494193331581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34558509079494193331581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((399745113650000000000 : Int) * 1 - (0 : Int) * 34558509079494193331581) * (34558509079494193331581 : Int) = (399745113650000000000 : Int) * 34558509079494193331581 * 1 := rfl
  have hBridge16 : (q11EdgeS001G005082F04AtanReduced - ((q11EdgeS001G005082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (399745113650000000000) (34558509079494193331581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34558509079494193331581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399745113650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34558509079494193331581 * 1 := rfl
  have hBridge22 : (q11EdgeS001G005082F04AtanReduced * ((q11EdgeS001G005082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G005082F04AtanReduced * ((q11EdgeS001G005082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34558509079494193331581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34558509079494193331581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (399745113650000000000 : Int) * 1 * (34558509079494193331581 : Int) = (399745113650000000000 : Int) * 34558509079494193331581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082F04AtanReduced - ((q11EdgeS001G005082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082F04AtanReduced * ((q11EdgeS001G005082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (399745113650000000000) (34558509079494193331581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G005082F04AtanRatio = N3.frac (399745113650000000000) (34558509079494193331581) := rfl
  have hInt35 : (34558509079494193331581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34558509079494193331581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (399745113650000000000 : Int) * 34558509079494193331581 = (399745113650000000000 : Int) * 34558509079494193331581 := rfl
  have hBridge38 : ((q11EdgeS001G005082F04AtanReduced - ((q11EdgeS001G005082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082F04AtanReduced * ((q11EdgeS001G005082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G005082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G005082F04AtanDown_exact : rdn q11EdgeS001G005082F04AtanRatio = q11EdgeS001G005082F04AtanDown := by
  have hBridge1 : q11EdgeS001G005082F04AtanRatio = N3.frac (399745113650000000000) (34558509079494193331581) := rfl
  have hInt2 : 0 < (34558509079494193331581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12718268591 : Int) * 34558509079494193331581 ≤ (399745113650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27294295526471719327629 rfl
  have hInt4 : (399745113650000000000 : Int) * 1099511627776 < ((12718268591 : Int)+1) * 34558509079494193331581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7264213553022474003951 rfl
  have hBridge5 : (rdn q11EdgeS001G005082F04AtanRatio) = N3.frac (12718268591) 1099511627776 := root129_rdn_cert (12718268591 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082F04AtanDown = N3.frac (12718268591) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12718268591 : Int) * 1099511627776 = (12718268591 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G005082F04AtanRatio) = q11EdgeS001G005082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G005082F04AtanUp_exact : rup q11EdgeS001G005082F04AtanRatio = q11EdgeS001G005082F04AtanUp := by
  have hBridge1 : q11EdgeS001G005082F04AtanRatio = N3.frac (399745113650000000000) (34558509079494193331581) := rfl
  have hInt2 : 0 < (34558509079494193331581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12718268592 : Int)-1) * 34558509079494193331581 < (399745113650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27294295526471719327628 rfl
  have hInt4 : (399745113650000000000 : Int) * 1099511627776 ≤ (12718268592 : Int) * 34558509079494193331581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7264213553022474003952 rfl
  have hBridge5 : (rup q11EdgeS001G005082F04AtanRatio) = N3.frac (12718268592) 1099511627776 := root129_rup_cert (12718268592 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082F04AtanUp = N3.frac (794891787) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12718268592 : Int) * 68719476736 = (794891787 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G005082F04AtanRatio) = q11EdgeS001G005082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G005082F04AtanH0 : Rat := ((1278156685870008151567436864515329586076134298684564742569127689130920894830256877211757744018966831905535484460842165818419 : Rat) / (495 * 2 ^ 400))
def q11EdgeS001G005082F04AtanH1 : Rat := ((352409569905047928537591749919682988249770204937669429494717091856020916660227561434753025276187821 : Rat) / (495 * 2 ^ 320))
def q11EdgeS001G005082F04AtanH2 : Rat := ((174901143994461554730136955692276216105005381114455956850507683745214672499 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G005082F04AtanH3 : Rat := ((144673606469785423908493860263587088872784783949055 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G005082F04AtanH4 : Rat := ((13296728226557345567640407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G005082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082F04AtanP1 : Rat := ((161754355952817125281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G005082F04AtanP2 : Rat := ((26164471669710664973425171738748849328961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G005082F04AtanP3 : Rat := ((4232217263779778330227362716371419026476672348422225918563041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G005082F04AtanP4 : Rat := ((684579577755091992688172132404360875601556890543542994152055739525921339993339521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G005082F04AtanP5 : Rat := ((110733728698226398545627567338888035268183907984459884449510357315652556062923235470749133086225530401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G005082F04AtanP6 : Rat := ((17911662967835593790611172650671558585926884940762791719882367836060804455594683740558351959790209805286939730510291167681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G005082F04AtanH6_exact : hsum (-q11EdgeS001G005082F04AtanDown ^ 2) 6 0 = q11EdgeS001G005082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G005082F04AtanDown = N3.frac (12718268591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12718268591 : Int) * (12718268591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161754355952817125281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F04AtanDown ^ 2) = (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) := pow_two q11EdgeS001G005082F04AtanDown
  have hBridge8 : (q11EdgeS001G005082F04AtanDown ^ 2) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F04AtanDown ^ 2)) = N3.frac (-161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G005082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G005082F04AtanH5_exact : hsum (-q11EdgeS001G005082F04AtanDown ^ 2) 5 1 = q11EdgeS001G005082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G005082F04AtanDown = N3.frac (12718268591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12718268591 : Int) * (12718268591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161754355952817125281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F04AtanDown ^ 2) = (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) := pow_two q11EdgeS001G005082F04AtanDown
  have hBridge8 : (q11EdgeS001G005082F04AtanDown ^ 2) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F04AtanDown ^ 2)) = N3.frac (-161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-161754355952817125281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F04AtanDown ^ 2)) * q11EdgeS001G005082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082F04AtanDown ^ 2)) * q11EdgeS001G005082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082F04AtanDown ^ 2)) * q11EdgeS001G005082F04AtanH6)) = q11EdgeS001G005082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F04AtanDown ^ 2) 5 0 q11EdgeS001G005082F04AtanH6 q11EdgeS001G005082F04AtanH5 q11EdgeS001G005082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1a51f8849302b972 : q11EdgeS001G005082F04AtanH4 = N3.frac (13296728226557345567640407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G005082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F04AtanH4_exact : hsum (-q11EdgeS001G005082F04AtanDown ^ 2) 4 2 = q11EdgeS001G005082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G005082F04AtanDown = N3.frac (12718268591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12718268591 : Int) * (12718268591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161754355952817125281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F04AtanDown ^ 2) = (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) := pow_two q11EdgeS001G005082F04AtanDown
  have hBridge8 : (q11EdgeS001G005082F04AtanDown ^ 2) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F04AtanDown ^ 2)) = N3.frac (-161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F04AtanH4 = N3.frac (13296728226557345567640407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1a51f8849302b972
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-161754355952817125281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-161754355952817125281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F04AtanDown ^ 2)) * q11EdgeS001G005082F04AtanH5) = N3.frac (-161754355952817125281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-161754355952817125281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296728226557345567640407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082F04AtanDown ^ 2)) * q11EdgeS001G005082F04AtanH5)) = N3.frac (13296728226557345567640407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296728226557345567640407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296728226557345567640407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082F04AtanDown ^ 2)) * q11EdgeS001G005082F04AtanH5)) = q11EdgeS001G005082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F04AtanDown ^ 2) 4 1 q11EdgeS001G005082F04AtanH5 q11EdgeS001G005082F04AtanH4 q11EdgeS001G005082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bf19cb4e0ea3c239 : q11EdgeS001G005082F04AtanH3 = N3.frac (144673606469785423908493860263587088872784783949055) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G005082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F04AtanH3_exact : hsum (-q11EdgeS001G005082F04AtanDown ^ 2) 3 3 = q11EdgeS001G005082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G005082F04AtanDown = N3.frac (12718268591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12718268591 : Int) * (12718268591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161754355952817125281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F04AtanDown ^ 2) = (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) := pow_two q11EdgeS001G005082F04AtanDown
  have hBridge8 : (q11EdgeS001G005082F04AtanDown ^ 2) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F04AtanDown ^ 2)) = N3.frac (-161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F04AtanH3 = N3.frac (144673606469785423908493860263587088872784783949055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bf19cb4e0ea3c239
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F04AtanH4 = N3.frac (13296728226557345567640407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1a51f8849302b972
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-161754355952817125281 : Int) * (13296728226557345567640407 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2150803710566427667276882189275724736076829367 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F04AtanDown ^ 2)) * q11EdgeS001G005082F04AtanH4) = N3.frac (-2150803710566427667276882189275724736076829367) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2150803710566427667276882189275724736076829367 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144673606469785423908493860263587088872784783949055 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082F04AtanDown ^ 2)) * q11EdgeS001G005082F04AtanH4)) = N3.frac (144673606469785423908493860263587088872784783949055) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144673606469785423908493860263587088872784783949055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144673606469785423908493860263587088872784783949055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082F04AtanDown ^ 2)) * q11EdgeS001G005082F04AtanH4)) = q11EdgeS001G005082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F04AtanDown ^ 2) 3 2 q11EdgeS001G005082F04AtanH4 q11EdgeS001G005082F04AtanH3 q11EdgeS001G005082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f2e1b6a491f0c743 : q11EdgeS001G005082F04AtanH2 = N3.frac (174901143994461554730136955692276216105005381114455956850507683745214672499) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G005082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F04AtanH2_exact : hsum (-q11EdgeS001G005082F04AtanDown ^ 2) 2 4 = q11EdgeS001G005082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G005082F04AtanDown = N3.frac (12718268591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12718268591 : Int) * (12718268591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161754355952817125281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F04AtanDown ^ 2) = (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) := pow_two q11EdgeS001G005082F04AtanDown
  have hBridge8 : (q11EdgeS001G005082F04AtanDown ^ 2) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F04AtanDown ^ 2)) = N3.frac (-161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F04AtanH2 = N3.frac (174901143994461554730136955692276216105005381114455956850507683745214672499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2e1b6a491f0c743
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F04AtanH3 = N3.frac (144673606469785423908493860263587088872784783949055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bf19cb4e0ea3c239
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-161754355952817125281 : Int) * (144673606469785423908493860263587088872784783949055 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-3343083719698779721899376254543392383104935246064000706266036550937065 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F04AtanDown ^ 2)) * q11EdgeS001G005082F04AtanH3) = N3.frac (-3343083719698779721899376254543392383104935246064000706266036550937065) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-3343083719698779721899376254543392383104935246064000706266036550937065 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174901143994461554730136955692276216105005381114455956850507683745214672499 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082F04AtanDown ^ 2)) * q11EdgeS001G005082F04AtanH3)) = N3.frac (174901143994461554730136955692276216105005381114455956850507683745214672499) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174901143994461554730136955692276216105005381114455956850507683745214672499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174901143994461554730136955692276216105005381114455956850507683745214672499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082F04AtanDown ^ 2)) * q11EdgeS001G005082F04AtanH3)) = q11EdgeS001G005082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F04AtanDown ^ 2) 2 3 q11EdgeS001G005082F04AtanH3 q11EdgeS001G005082F04AtanH2 q11EdgeS001G005082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bdbb38d4b4415deb : q11EdgeS001G005082F04AtanH1 = N3.frac (352409569905047928537591749919682988249770204937669429494717091856020916660227561434753025276187821) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G005082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F04AtanH1_exact : hsum (-q11EdgeS001G005082F04AtanDown ^ 2) 1 5 = q11EdgeS001G005082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G005082F04AtanDown = N3.frac (12718268591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12718268591 : Int) * (12718268591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161754355952817125281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F04AtanDown ^ 2) = (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) := pow_two q11EdgeS001G005082F04AtanDown
  have hBridge8 : (q11EdgeS001G005082F04AtanDown ^ 2) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F04AtanDown ^ 2)) = N3.frac (-161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F04AtanH1 = N3.frac (352409569905047928537591749919682988249770204937669429494717091856020916660227561434753025276187821) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bdbb38d4b4415deb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F04AtanH2 = N3.frac (174901143994461554730136955692276216105005381114455956850507683745214672499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2e1b6a491f0c743
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-161754355952817125281 : Int) * (174901143994461554730136955692276216105005381114455956850507683745214672499 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-28291021902235057586831598293110659676041251178277546544773434645338093578129319035719068347219 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F04AtanDown ^ 2)) * q11EdgeS001G005082F04AtanH2) = N3.frac (-28291021902235057586831598293110659676041251178277546544773434645338093578129319035719068347219) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-28291021902235057586831598293110659676041251178277546544773434645338093578129319035719068347219 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352409569905047928537591749919682988249770204937669429494717091856020916660227561434753025276187821 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082F04AtanDown ^ 2)) * q11EdgeS001G005082F04AtanH2)) = N3.frac (352409569905047928537591749919682988249770204937669429494717091856020916660227561434753025276187821) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352409569905047928537591749919682988249770204937669429494717091856020916660227561434753025276187821 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352409569905047928537591749919682988249770204937669429494717091856020916660227561434753025276187821 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082F04AtanDown ^ 2)) * q11EdgeS001G005082F04AtanH2)) = q11EdgeS001G005082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F04AtanDown ^ 2) 1 4 q11EdgeS001G005082F04AtanH2 q11EdgeS001G005082F04AtanH1 q11EdgeS001G005082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cbbaf0bbd6f2c8b8 : q11EdgeS001G005082F04AtanH0 = N3.frac (1278156685870008151567436864515329586076134298684564742569127689130920894830256877211757744018966831905535484460842165818419) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G005082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F04AtanH0_exact : hsum (-q11EdgeS001G005082F04AtanDown ^ 2) 0 6 = q11EdgeS001G005082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G005082F04AtanDown = N3.frac (12718268591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12718268591 : Int) * (12718268591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161754355952817125281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F04AtanDown ^ 2) = (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) := pow_two q11EdgeS001G005082F04AtanDown
  have hBridge8 : (q11EdgeS001G005082F04AtanDown ^ 2) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F04AtanDown ^ 2)) = N3.frac (-161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F04AtanH0 = N3.frac (1278156685870008151567436864515329586076134298684564742569127689130920894830256877211757744018966831905535484460842165818419) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cbbaf0bbd6f2c8b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F04AtanH1 = N3.frac (352409569905047928537591749919682988249770204937669429494717091856020916660227561434753025276187821) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bdbb38d4b4415deb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-161754355952817125281 : Int) * (352409569905047928537591749919682988249770204937669429494717091856020916660227561434753025276187821 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-57003783011600312243125626161291717070068765900896282048692356699678068079514129916705854701394655236585665667843402701 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F04AtanDown ^ 2)) * q11EdgeS001G005082F04AtanH1) = N3.frac (-57003783011600312243125626161291717070068765900896282048692356699678068079514129916705854701394655236585665667843402701) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-57003783011600312243125626161291717070068765900896282048692356699678068079514129916705854701394655236585665667843402701 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1278156685870008151567436864515329586076134298684564742569127689130920894830256877211757744018966831905535484460842165818419 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082F04AtanDown ^ 2)) * q11EdgeS001G005082F04AtanH1)) = N3.frac (1278156685870008151567436864515329586076134298684564742569127689130920894830256877211757744018966831905535484460842165818419) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1278156685870008151567436864515329586076134298684564742569127689130920894830256877211757744018966831905535484460842165818419 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1278156685870008151567436864515329586076134298684564742569127689130920894830256877211757744018966831905535484460842165818419 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082F04AtanDown ^ 2)) * q11EdgeS001G005082F04AtanH1)) = q11EdgeS001G005082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F04AtanDown ^ 2) 0 5 q11EdgeS001G005082F04AtanH1 q11EdgeS001G005082F04AtanH0 q11EdgeS001G005082F04AtanH1_exact hBridge33
theorem q11EdgeS001G005082F04AtanP0_exact : (q11EdgeS001G005082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G005082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G005082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cb2b7f0bab589221 : q11EdgeS001G005082F04AtanP1 = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G005082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F04AtanP1_exact : (q11EdgeS001G005082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G005082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G005082F04AtanP1 = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cb2b7f0bab589221
  have hBridge2 : q11EdgeS001G005082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082F04AtanDown = N3.frac (12718268591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12718268591 : Int) * (12718268591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161754355952817125281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F04AtanDown ^ 2) = (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) := pow_two q11EdgeS001G005082F04AtanDown
  have hBridge10 : (q11EdgeS001G005082F04AtanDown ^ 2) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (161754355952817125281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161754355952817125281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F04AtanP0 * (q11EdgeS001G005082F04AtanDown ^ 2)) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (161754355952817125281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (161754355952817125281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F04AtanP0 * (q11EdgeS001G005082F04AtanDown ^ 2)) = q11EdgeS001G005082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F04AtanDown ^ 2) 0 q11EdgeS001G005082F04AtanP0 q11EdgeS001G005082F04AtanP1 q11EdgeS001G005082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_265d20bdee35234b : q11EdgeS001G005082F04AtanP2 = N3.frac (26164471669710664973425171738748849328961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G005082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F04AtanP2_exact : (q11EdgeS001G005082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G005082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G005082F04AtanP2 = N3.frac (26164471669710664973425171738748849328961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_265d20bdee35234b
  have hBridge2 : q11EdgeS001G005082F04AtanP1 = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cb2b7f0bab589221
  have hBridge3 : q11EdgeS001G005082F04AtanDown = N3.frac (12718268591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12718268591 : Int) * (12718268591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161754355952817125281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F04AtanDown ^ 2) = (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) := pow_two q11EdgeS001G005082F04AtanDown
  have hBridge10 : (q11EdgeS001G005082F04AtanDown ^ 2) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (161754355952817125281 : Int) * (161754355952817125281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (26164471669710664973425171738748849328961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F04AtanP1 * (q11EdgeS001G005082F04AtanDown ^ 2)) = N3.frac (26164471669710664973425171738748849328961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26164471669710664973425171738748849328961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (26164471669710664973425171738748849328961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F04AtanP1 * (q11EdgeS001G005082F04AtanDown ^ 2)) = q11EdgeS001G005082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F04AtanDown ^ 2) 1 q11EdgeS001G005082F04AtanP1 q11EdgeS001G005082F04AtanP2 q11EdgeS001G005082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b11076c9160d236b : q11EdgeS001G005082F04AtanP3 = N3.frac (4232217263779778330227362716371419026476672348422225918563041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G005082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F04AtanP3_exact : (q11EdgeS001G005082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G005082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G005082F04AtanP3 = N3.frac (4232217263779778330227362716371419026476672348422225918563041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b11076c9160d236b
  have hBridge2 : q11EdgeS001G005082F04AtanP2 = N3.frac (26164471669710664973425171738748849328961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_265d20bdee35234b
  have hBridge3 : q11EdgeS001G005082F04AtanDown = N3.frac (12718268591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12718268591 : Int) * (12718268591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161754355952817125281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F04AtanDown ^ 2) = (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) := pow_two q11EdgeS001G005082F04AtanDown
  have hBridge10 : (q11EdgeS001G005082F04AtanDown ^ 2) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26164471669710664973425171738748849328961 : Int) * (161754355952817125281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4232217263779778330227362716371419026476672348422225918563041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F04AtanP2 * (q11EdgeS001G005082F04AtanDown ^ 2)) = N3.frac (4232217263779778330227362716371419026476672348422225918563041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4232217263779778330227362716371419026476672348422225918563041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4232217263779778330227362716371419026476672348422225918563041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F04AtanP2 * (q11EdgeS001G005082F04AtanDown ^ 2)) = q11EdgeS001G005082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F04AtanDown ^ 2) 2 q11EdgeS001G005082F04AtanP2 q11EdgeS001G005082F04AtanP3 q11EdgeS001G005082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c373b3898f21e99e : q11EdgeS001G005082F04AtanP4 = N3.frac (684579577755091992688172132404360875601556890543542994152055739525921339993339521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G005082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F04AtanP4_exact : (q11EdgeS001G005082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G005082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G005082F04AtanP4 = N3.frac (684579577755091992688172132404360875601556890543542994152055739525921339993339521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c373b3898f21e99e
  have hBridge2 : q11EdgeS001G005082F04AtanP3 = N3.frac (4232217263779778330227362716371419026476672348422225918563041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b11076c9160d236b
  have hBridge3 : q11EdgeS001G005082F04AtanDown = N3.frac (12718268591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12718268591 : Int) * (12718268591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161754355952817125281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F04AtanDown ^ 2) = (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) := pow_two q11EdgeS001G005082F04AtanDown
  have hBridge10 : (q11EdgeS001G005082F04AtanDown ^ 2) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4232217263779778330227362716371419026476672348422225918563041 : Int) * (161754355952817125281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (684579577755091992688172132404360875601556890543542994152055739525921339993339521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F04AtanP3 * (q11EdgeS001G005082F04AtanDown ^ 2)) = N3.frac (684579577755091992688172132404360875601556890543542994152055739525921339993339521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (684579577755091992688172132404360875601556890543542994152055739525921339993339521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (684579577755091992688172132404360875601556890543542994152055739525921339993339521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F04AtanP3 * (q11EdgeS001G005082F04AtanDown ^ 2)) = q11EdgeS001G005082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F04AtanDown ^ 2) 3 q11EdgeS001G005082F04AtanP3 q11EdgeS001G005082F04AtanP4 q11EdgeS001G005082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2632e1740f8d7223 : q11EdgeS001G005082F04AtanP5 = N3.frac (110733728698226398545627567338888035268183907984459884449510357315652556062923235470749133086225530401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G005082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F04AtanP5_exact : (q11EdgeS001G005082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G005082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G005082F04AtanP5 = N3.frac (110733728698226398545627567338888035268183907984459884449510357315652556062923235470749133086225530401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2632e1740f8d7223
  have hBridge2 : q11EdgeS001G005082F04AtanP4 = N3.frac (684579577755091992688172132404360875601556890543542994152055739525921339993339521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c373b3898f21e99e
  have hBridge3 : q11EdgeS001G005082F04AtanDown = N3.frac (12718268591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12718268591 : Int) * (12718268591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161754355952817125281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F04AtanDown ^ 2) = (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) := pow_two q11EdgeS001G005082F04AtanDown
  have hBridge10 : (q11EdgeS001G005082F04AtanDown ^ 2) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (684579577755091992688172132404360875601556890543542994152055739525921339993339521 : Int) * (161754355952817125281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (110733728698226398545627567338888035268183907984459884449510357315652556062923235470749133086225530401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F04AtanP4 * (q11EdgeS001G005082F04AtanDown ^ 2)) = N3.frac (110733728698226398545627567338888035268183907984459884449510357315652556062923235470749133086225530401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110733728698226398545627567338888035268183907984459884449510357315652556062923235470749133086225530401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (110733728698226398545627567338888035268183907984459884449510357315652556062923235470749133086225530401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F04AtanP4 * (q11EdgeS001G005082F04AtanDown ^ 2)) = q11EdgeS001G005082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F04AtanDown ^ 2) 4 q11EdgeS001G005082F04AtanP4 q11EdgeS001G005082F04AtanP5 q11EdgeS001G005082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_500311db5860882f : q11EdgeS001G005082F04AtanP6 = N3.frac (17911662967835593790611172650671558585926884940762791719882367836060804455594683740558351959790209805286939730510291167681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G005082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F04AtanP6_exact : (q11EdgeS001G005082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G005082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G005082F04AtanP6 = N3.frac (17911662967835593790611172650671558585926884940762791719882367836060804455594683740558351959790209805286939730510291167681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_500311db5860882f
  have hBridge2 : q11EdgeS001G005082F04AtanP5 = N3.frac (110733728698226398545627567338888035268183907984459884449510357315652556062923235470749133086225530401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2632e1740f8d7223
  have hBridge3 : q11EdgeS001G005082F04AtanDown = N3.frac (12718268591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12718268591 : Int) * (12718268591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161754355952817125281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F04AtanDown ^ 2) = (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanDown) := pow_two q11EdgeS001G005082F04AtanDown
  have hBridge10 : (q11EdgeS001G005082F04AtanDown ^ 2) = N3.frac (161754355952817125281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110733728698226398545627567338888035268183907984459884449510357315652556062923235470749133086225530401 : Int) * (161754355952817125281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (17911662967835593790611172650671558585926884940762791719882367836060804455594683740558351959790209805286939730510291167681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F04AtanP5 * (q11EdgeS001G005082F04AtanDown ^ 2)) = N3.frac (17911662967835593790611172650671558585926884940762791719882367836060804455594683740558351959790209805286939730510291167681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17911662967835593790611172650671558585926884940762791719882367836060804455594683740558351959790209805286939730510291167681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (17911662967835593790611172650671558585926884940762791719882367836060804455594683740558351959790209805286939730510291167681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F04AtanP5 * (q11EdgeS001G005082F04AtanDown ^ 2)) = q11EdgeS001G005082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F04AtanDown ^ 2) 5 q11EdgeS001G005082F04AtanP5 q11EdgeS001G005082F04AtanP6 q11EdgeS001G005082F04AtanP5_exact hBridge19
def q11EdgeS001G005082F04AtanSeries : QI := ⟨((255478933152650337987956778152528876539853194452472287412641424673929887003212003327006776370272728590054482939827061036188216603159415269947784370212981079007 : Rat) / (6435 * 2 ^ 520)), ((255478933172738789909240413688756585750835221005025255007846148235881172966967687796553141575705707408161293454704274931843580943791826881894159066315799757857 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G005082F04AtanShifted : QI := ⟨((255478933152650337987956778152528876539853194452472287412641424673929887003212003327006776370272728590054482939827061036188216603159415269947784370212981079007 : Rat) / (6435 * 2 ^ 520)), ((255478933172738789909240413688756585750835221005025255007846148235881172966967687796553141575705707408161293454704274931843580943791826881894159066315799757857 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G005082F04AtanPositive : QI := ⟨((656880639731305718446646207056058023789205613479558839630624142706951397050843929253391113039081112569721241925899827517700467877231318960360754107334329982204408460155343651 : Rat) / (122737884521484375 * 2 ^ 520)), ((656880639731688875261826433723339725697331554864022624439317585317749407147153383510768619126734134774246779201863007373978937320555271824351892082608382796424546717756763357 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS001G005082F04AtanValue : QI := ⟨((214298890597 : Rat) / 137438953472), ((857195562389 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_13b78f84144c0db6 : q11EdgeS001G005082F04AtanSeries.lo = N3.frac (255478933152650337987956778152528876539853194452472287412641424673929887003212003327006776370272728590054482939827061036188216603159415269947784370212981079007) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c1c28c79c2c8949 : q11EdgeS001G005082F04AtanSeries.hi = N3.frac (255478933172738789909240413688756585750835221005025255007846148235881172966967687796553141575705707408161293454704274931843580943791826881894159066315799757857) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F04AtanSeries_exact : atser q11EdgeS001G005082F04AtanRatio = q11EdgeS001G005082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G005082F04AtanRatio q11EdgeS001G005082F04AtanDown q11EdgeS001G005082F04AtanUp q11EdgeS001G005082F04AtanH0 q11EdgeS001G005082F04AtanP6 q11EdgeS001G005082F04AtanSeries
    q11EdgeS001G005082F04AtanDown_exact q11EdgeS001G005082F04AtanUp_exact q11EdgeS001G005082F04AtanH0_exact q11EdgeS001G005082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F04AtanDown = N3.frac (12718268591) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G005082F04AtanUp = N3.frac (794891787) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G005082F04AtanH0 = N3.frac (1278156685870008151567436864515329586076134298684564742569127689130920894830256877211757744018966831905535484460842165818419) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cbbaf0bbd6f2c8b8
  have hBridge7 : q11EdgeS001G005082F04AtanP6 = N3.frac (17911662967835593790611172650671558585926884940762791719882367836060804455594683740558351959790209805286939730510291167681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_500311db5860882f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (12718268591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12718268591 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G005082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (12718268591 : Int) * (1278156685870008151567436864515329586076134298684564742569127689130920894830256877211757744018966831905535484460842165818419 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (16255940032277178182994099692340838712605129785657712381922937334942203303625270317904042171657443966494948631054297486936812176977629 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanH0) = N3.frac (16255940032277178182994099692340838712605129785657712381922937334942203303625270317904042171657443966494948631054297486936812176977629) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12718268591 : Int) * (17911662967835593790611172650671558585926884940762791719882367836060804455594683740558351959790209805286939730510291167681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (227805340536401275758964707816714298620410275364574309512454789064080766473782720444121680532923120315881111317059040560181976607471 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanP6) = N3.frac (227805340536401275758964707816714298620410275364574309512454789064080766473782720444121680532923120315881111317059040560181976607471) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (227805340536401275758964707816714298620410275364574309512454789064080766473782720444121680532923120315881111317059040560181976607471 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (227805340536401275758964707816714298620410275364574309512454789064080766473782720444121680532923120315881111317059040560181976607471 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanP6) / (13 : Rat)) = N3.frac (227805340536401275758964707816714298620410275364574309512454789064080766473782720444121680532923120315881111317059040560181976607471) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((16255940032277178182994099692340838712605129785657712381922937334942203303625270317904042171657443966494948631054297486936812176977629 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (227805340536401275758964707816714298620410275364574309512454789064080766473782720444121680532923120315881111317059040560181976607471 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (255478933152650337987956778152528876539853194452472287412641424673929887003212003327006776370272728590054482939827061036188216603159415269947784370212981079007 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanH0) - ((q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanP6) / (13 : Rat))) = N3.frac (255478933152650337987956778152528876539853194452472287412641424673929887003212003327006776370272728590054482939827061036188216603159415269947784370212981079007) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((16255940032277178182994099692340838712605129785657712381922937334942203303625270317904042171657443966494948631054297486936812176977629 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (227805340536401275758964707816714298620410275364574309512454789064080766473782720444121680532923120315881111317059040560181976607471 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (255478933152650337987957003679816007577116195827533025959797058880102497931778420657247949810231537634947722620290788630077329325459619158397938950369822475297 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanH0) + ((q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanP6) / (13 : Rat))) = N3.frac (255478933152650337987957003679816007577116195827533025959797058880102497931778420657247949810231537634947722620290788630077329325459619158397938950369822475297) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((794891787 : Int) * 1099511627776 - (12718268591 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G005082F04AtanUp - q11EdgeS001G005082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((255478933152650337987957003679816007577116195827533025959797058880102497931778420657247949810231537634947722620290788630077329325459619158397938950369822475297 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (255478933172738789909240413688756585750835221005025255007846148235881172966967687796553141575705707408161293454704274931843580943791826881894159066315799757857 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanH0) + ((q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G005082F04AtanUp - q11EdgeS001G005082F04AtanDown)) = N3.frac (255478933172738789909240413688756585750835221005025255007846148235881172966967687796553141575705707408161293454704274931843580943791826881894159066315799757857) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G005082F04AtanSeries.lo = N3.frac (255478933152650337987956778152528876539853194452472287412641424673929887003212003327006776370272728590054482939827061036188216603159415269947784370212981079007) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13b78f84144c0db6
  have hBridge52 : q11EdgeS001G005082F04AtanSeries.hi = N3.frac (255478933172738789909240413688756585750835221005025255007846148235881172966967687796553141575705707408161293454704274931843580943791826881894159066315799757857) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c1c28c79c2c8949
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (255478933152650337987956778152528876539853194452472287412641424673929887003212003327006776370272728590054482939827061036188216603159415269947784370212981079007 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (255478933152650337987956778152528876539853194452472287412641424673929887003212003327006776370272728590054482939827061036188216603159415269947784370212981079007 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanH0) - ((q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanP6) / (13 : Rat))) = q11EdgeS001G005082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (255478933172738789909240413688756585750835221005025255007846148235881172966967687796553141575705707408161293454704274931843580943791826881894159066315799757857 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (255478933172738789909240413688756585750835221005025255007846148235881172966967687796553141575705707408161293454704274931843580943791826881894159066315799757857 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanH0) + ((q11EdgeS001G005082F04AtanDown * q11EdgeS001G005082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G005082F04AtanUp - q11EdgeS001G005082F04AtanDown)) = q11EdgeS001G005082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_598181382fc88cf1 : q11EdgeS001G005082F04AtanShifted.lo = N3.frac (255478933152650337987956778152528876539853194452472287412641424673929887003212003327006776370272728590054482939827061036188216603159415269947784370212981079007) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55479acdc1971411 : q11EdgeS001G005082F04AtanShifted.hi = N3.frac (255478933172738789909240413688756585750835221005025255007846148235881172966967687796553141575705707408161293454704274931843580943791826881894159066315799757857) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F04AtanShifted_exact : atanS q11EdgeS001G005082F04AtanReduced = q11EdgeS001G005082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G005082F04AtanReduced q11EdgeS001G005082F04AtanRatio q11EdgeS001G005082F04AtanIndex q11EdgeS001G005082F04AtanSeries q11EdgeS001G005082F04AtanShifted
    q11EdgeS001G005082F04AtanIndex_exact q11EdgeS001G005082F04AtanRatio_exact q11EdgeS001G005082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F04AtanSeries.lo = N3.frac (255478933152650337987956778152528876539853194452472287412641424673929887003212003327006776370272728590054482939827061036188216603159415269947784370212981079007) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13b78f84144c0db6
  have hBridge5 : q11EdgeS001G005082F04AtanSeries.hi = N3.frac (255478933172738789909240413688756585750835221005025255007846148235881172966967687796553141575705707408161293454704274931843580943791826881894159066315799757857) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c1c28c79c2c8949
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (255478933152650337987956778152528876539853194452472287412641424673929887003212003327006776370272728590054482939827061036188216603159415269947784370212981079007 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (255478933152650337987956778152528876539853194452472287412641424673929887003212003327006776370272728590054482939827061036188216603159415269947784370212981079007 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G005082F04AtanSeries.lo) = N3.frac (255478933152650337987956778152528876539853194452472287412641424673929887003212003327006776370272728590054482939827061036188216603159415269947784370212981079007) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (255478933172738789909240413688756585750835221005025255007846148235881172966967687796553141575705707408161293454704274931843580943791826881894159066315799757857 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (255478933172738789909240413688756585750835221005025255007846148235881172966967687796553141575705707408161293454704274931843580943791826881894159066315799757857 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G005082F04AtanSeries.hi) = N3.frac (255478933172738789909240413688756585750835221005025255007846148235881172966967687796553141575705707408161293454704274931843580943791826881894159066315799757857) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G005082F04AtanShifted.lo = N3.frac (255478933152650337987956778152528876539853194452472287412641424673929887003212003327006776370272728590054482939827061036188216603159415269947784370212981079007) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_598181382fc88cf1
  have hBridge17 : q11EdgeS001G005082F04AtanShifted.hi = N3.frac (255478933172738789909240413688756585750835221005025255007846148235881172966967687796553141575705707408161293454704274931843580943791826881894159066315799757857) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55479acdc1971411
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (255478933152650337987956778152528876539853194452472287412641424673929887003212003327006776370272728590054482939827061036188216603159415269947784370212981079007 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (255478933152650337987956778152528876539853194452472287412641424673929887003212003327006776370272728590054482939827061036188216603159415269947784370212981079007 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G005082F04AtanSeries.lo) = q11EdgeS001G005082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (255478933172738789909240413688756585750835221005025255007846148235881172966967687796553141575705707408161293454704274931843580943791826881894159066315799757857 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (255478933172738789909240413688756585750835221005025255007846148235881172966967687796553141575705707408161293454704274931843580943791826881894159066315799757857 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G005082F04AtanSeries.hi) = q11EdgeS001G005082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G005082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_014917d97d9b70da : q11EdgeS001G005082F04AtanPositive.lo = N3.frac (656880639731305718446646207056058023789205613479558839630624142706951397050843929253391113039081112569721241925899827517700467877231318960360754107334329982204408460155343651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ac82740b5e05c147 : q11EdgeS001G005082F04AtanPositive.hi = N3.frac (656880639731688875261826433723339725697331554864022624439317585317749407147153383510768619126734134774246779201863007373978937320555271824351892082608382796424546717756763357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F04AtanPositive_exact : atanP q11EdgeS001G005082F04AtanMagnitude = q11EdgeS001G005082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G005082F04AtanMagnitude q11EdgeS001G005082F04AtanReduced q11EdgeS001G005082F04AtanShifted q11EdgeS001G005082F04AtanPositive
    q11EdgeS001G005082F04AtanReduced_exact q11EdgeS001G005082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F04AtanMagnitude = N3.frac (34558509079494193331581) (399745113650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt7 : (1 : Int) * 399745113650000000000 < (34558509079494193331581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34158763965844193331580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G005082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G005082F04AtanShifted.lo = N3.frac (255478933152650337987956778152528876539853194452472287412641424673929887003212003327006776370272728590054482939827061036188216603159415269947784370212981079007) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_598181382fc88cf1
  have hBridge24 : q11EdgeS001G005082F04AtanShifted.hi = N3.frac (255478933172738789909240413688756585750835221005025255007846148235881172966967687796553141575705707408161293454704274931843580943791826881894159066315799757857) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55479acdc1971411
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (255478933172738789909240413688756585750835221005025255007846148235881172966967687796553141575705707408161293454704274931843580943791826881894159066315799757857 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (656880639731305718446646207056058023789205613479558839630624142706951397050843929253391113039081112569721241925899827517700467877231318960360754107334329982204408460155343651 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082F04AtanShifted.hi) = N3.frac (656880639731305718446646207056058023789205613479558839630624142706951397050843929253391113039081112569721241925899827517700467877231318960360754107334329982204408460155343651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (255478933152650337987956778152528876539853194452472287412641424673929887003212003327006776370272728590054482939827061036188216603159415269947784370212981079007 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (656880639731688875261826433723339725697331554864022624439317585317749407147153383510768619126734134774246779201863007373978937320555271824351892082608382796424546717756763357 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082F04AtanShifted.lo) = N3.frac (656880639731688875261826433723339725697331554864022624439317585317749407147153383510768619126734134774246779201863007373978937320555271824351892082608382796424546717756763357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G005082F04AtanPositive.lo = N3.frac (656880639731305718446646207056058023789205613479558839630624142706951397050843929253391113039081112569721241925899827517700467877231318960360754107334329982204408460155343651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_014917d97d9b70da
  have hBridge46 : q11EdgeS001G005082F04AtanPositive.hi = N3.frac (656880639731688875261826433723339725697331554864022624439317585317749407147153383510768619126734134774246779201863007373978937320555271824351892082608382796424546717756763357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac82740b5e05c147
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (656880639731305718446646207056058023789205613479558839630624142706951397050843929253391113039081112569721241925899827517700467877231318960360754107334329982204408460155343651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (656880639731305718446646207056058023789205613479558839630624142706951397050843929253391113039081112569721241925899827517700467877231318960360754107334329982204408460155343651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082F04AtanShifted.hi) = q11EdgeS001G005082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (656880639731688875261826433723339725697331554864022624439317585317749407147153383510768619126734134774246779201863007373978937320555271824351892082608382796424546717756763357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (656880639731688875261826433723339725697331554864022624439317585317749407147153383510768619126734134774246779201863007373978937320555271824351892082608382796424546717756763357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082F04AtanShifted.lo) = q11EdgeS001G005082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G005082F04AtanValue_exact : atanI q11EdgeS001G005082F04AtanArgument = q11EdgeS001G005082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G005082F04AtanArgument q11EdgeS001G005082F04AtanMagnitude q11EdgeS001G005082F04AtanPositive q11EdgeS001G005082F04AtanValue
    q11EdgeS001G005082F04AtanMagnitude_exact q11EdgeS001G005082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F04AtanArgument = N3.frac (34558509079494193331581) (399745113650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt7 : (0 : Int) * 399745113650000000000 ≤ (34558509079494193331581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34558509079494193331581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G005082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082F04AtanPositive.lo = N3.frac (656880639731305718446646207056058023789205613479558839630624142706951397050843929253391113039081112569721241925899827517700467877231318960360754107334329982204408460155343651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_014917d97d9b70da
  have hBridge10 : q11EdgeS001G005082F04AtanPositive.hi = N3.frac (656880639731688875261826433723339725697331554864022624439317585317749407147153383510768619126734134774246779201863007373978937320555271824351892082608382796424546717756763357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac82740b5e05c147
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1714391124776 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (656880639731305718446646207056058023789205613479558839630624142706951397050843929253391113039081112569721241925899827517700467877231318960360754107334329982204408460155343651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 147172938987300540608453974076165640689736841641540961144025062104841230065218183841317824871329579109800153082084561881948073447617268118249822002893087588587535535676850176 rfl
  have hInt13 : (656880639731305718446646207056058023789205613479558839630624142706951397050843929253391113039081112569721241925899827517700467877231318960360754107334329982204408460155343651 : Int) * 1099511627776 < ((1714391124776 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 274112432248932918062243539905546370200544989684201477262474536969131189532063431372159036011014285915518963165132419256938187469838181967713559497859603611412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS001G005082F04AtanPositive.lo) = N3.frac (1714391124776) 1099511627776 := root129_rdn_cert (1714391124776 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1714391124778 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (656880639731688875261826433723339725697331554864022624439317585317749407147153383510768619126734134774246779201863007373978937320555271824351892082608382796424546717756763357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 147172941303346091689304086237612643043594082244106363513284778365759391215291543990564743572731198139721838852661251914057802107755069264469089961918332003696921888300204031 rfl
  have hInt17 : (656880639731688875261826433723339725697331554864022624439317585317749407147153383510768619126734134774246779201863007373978937320555271824351892082608382796424546717756763357 : Int) * 1099511627776 ≤ (1714391124778 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 274112429932887366981393427744099367846687749081636074893214820708213028381990071222912117309612666885597277394555729224828458809700380821494291538834359196303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS001G005082F04AtanPositive.hi) = N3.frac (1714391124778) 1099511627776 := root129_rup_cert (1714391124778 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G005082F04AtanValue.lo = N3.frac (214298890597) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G005082F04AtanValue.hi = N3.frac (857195562389) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1714391124776 : Int) * 137438953472 = (214298890597 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G005082F04AtanPositive.lo) = q11EdgeS001G005082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1714391124778 : Int) * 549755813888 = (857195562389 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G005082F04AtanPositive.hi) = q11EdgeS001G005082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G005082F04 : EV := ⟨⟨((1802874056185 : Rat) / 274877906944), ((7211496224969 : Rat) / 1099511627776)⟩, ⟨((4248655127311 : Rat) / 2199023255552), ((4248655127377 : Rat) / 2199023255552)⟩, ⟨((214298890597 : Rat) / 137438953472), ((857195562389 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G005082F04AtU_exact : edge q11EdgeS001G005082F04U q11EdgeS001G005082Y = q11EdgeS001G005082F04 := by
  refine q11Edge082_exact q11EdgeS001G005082F04U q11EdgeS001G005082Y q11EdgeS001G005082F04LogArgument q11EdgeS001G005082F04AtanArgument q11EdgeS001G005082F04LogValue q11EdgeS001G005082F04AtanValue q11EdgeS001G005082F04
    q11EdgeS001G005082F04LogArgument_exact q11EdgeS001G005082F04AtanArgument_exact q11EdgeS001G005082F04LogValue_exact q11EdgeS001G005082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F04U = N3.frac (34558509079494193331581) (5006094321461720845000) := rfl
  have hBridge5 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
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
  have hInt17 : 0 < (5006094321461720845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5006094321461720844999 rfl
  have hInt18 : (0 : Int) * 5006094321461720845000 ≤ (34558509079494193331581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34558509079494193331581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G005082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001218864292344169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001218864292344168 rfl
  have hInt22 : (0 : Int) * 1001218864292344169 ≤ (79949022730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79949022730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G005082F04LogValue.lo = N3.frac (4248655127311) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G005082F04LogValue.hi = N3.frac (4248655127377) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4248655127311 : Int) * (2199023255552 : Int) = (4248655127311 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F04LogValue.lo) = N3.frac (4248655127311) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4248655127377 : Int) * (2199023255552 : Int) = (4248655127377 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F04LogValue.hi) = N3.frac (4248655127377) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G005082F04AtanValue.lo = N3.frac (214298890597) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G005082F04AtanValue.hi = N3.frac (857195562389) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4248655127311 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049631871759 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F04LogValue.lo) - (1 : Rat)) = N3.frac (2049631871759) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34558509079494193331581 : Int) * (2049631871759 : Int) * (11008517832381133795920120381440000 : Int) = (70832221649804079603180181156720979 : Int) * 5006094321461720845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F04LogValue.lo) - (1 : Rat))) = N3.frac (70832221649804079603180181156720979) (11008517832381133795920120381440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075050569568470097257824256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79949022730000000 : Int) * (214298890597 : Int) * (1075050569568470097257824256 : Int) = (133851459963697939607890625 : Int) * 1001218864292344169 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G005082Y * q11EdgeS001G005082F04AtanValue.lo) = N3.frac (133851459963697939607890625) (1075050569568470097257824256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075050569568470097257824256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((70832221649804079603180181156720979 : Int) * 1075050569568470097257824256 + (133851459963697939607890625 : Int) * 11008517832381133795920120381440000) * (11008517832381133795920120381440000 : Int) = (72202860599832346504764981156720979 : Int) * 11008517832381133795920120381440000 * 1075050569568470097257824256 := rfl
  have hBridge57 : ((q11EdgeS001G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F04AtanValue.lo)) = N3.frac (72202860599832346504764981156720979) (11008517832381133795920120381440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4248655127377 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049631871825 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F04LogValue.hi) - (1 : Rat)) = N3.frac (2049631871825) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (440340713295245351836804815257600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34558509079494193331581 : Int) * (2049631871825 : Int) * (440340713295245351836804815257600 : Int) = (2833288866083397648097071916664213 : Int) * 5006094321461720845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F04LogValue.hi) - (1 : Rat))) = N3.frac (2833288866083397648097071916664213) (440340713295245351836804815257600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4300202278273880389031297024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79949022730000000 : Int) * (857195562389 : Int) * (4300202278273880389031297024 : Int) = (535405839855416360171640625 : Int) * 1001218864292344169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G005082Y * q11EdgeS001G005082F04AtanValue.hi) = N3.frac (535405839855416360171640625) (4300202278273880389031297024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (440340713295245351836804815257600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4300202278273880389031297024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (440340713295245351836804815257600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2833288866083397648097071916664213 : Int) * 4300202278273880389031297024 + (535405839855416360171640625 : Int) * 440340713295245351836804815257600) * (440340713295245351836804815257600 : Int) = (2888114424084592283378647916664213 : Int) * 440340713295245351836804815257600 * 4300202278273880389031297024 := rfl
  have hBridge77 : ((q11EdgeS001G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F04AtanValue.hi)) = N3.frac (2888114424084592283378647916664213) (440340713295245351836804815257600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11008517832381133795920120381440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7211496224740 : Int) * 11008517832381133795920120381440000 ≤ (72202860599832346504764981156720979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5764564073034826587362218112712704 rfl
  have hInt80 : (72202860599832346504764981156720979 : Int) * 1099511627776 < ((7211496224740 : Int)+1) * 11008517832381133795920120381440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5243953759346307208557902268727295 rfl
  have hBridge81 : (rdn ((q11EdgeS001G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F04AtanValue.lo))) = N3.frac (7211496224740) 1099511627776 := root129_rdn_cert (7211496224740 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (440340713295245351836804815257600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7211496224969 : Int)-1) * 440340713295245351836804815257600 < (2888114424084592283378647916664213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216577824478949780232983164223487 rfl
  have hInt84 : (2888114424084592283378647916664213 : Int) * 1099511627776 ≤ (7211496224969 : Int) * 440340713295245351836804815257600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 223762888816295571603821651034112 rfl
  have hBridge85 : (rup ((q11EdgeS001G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F04AtanValue.hi))) = N3.frac (7211496224969) 1099511627776 := root129_rup_cert (7211496224969 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G005082F04.g.lo = N3.frac (1802874056185) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7211496224740 : Int) * 274877906944 = (1802874056185 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F04AtanValue.lo))) = q11EdgeS001G005082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G005082F04.g.hi = N3.frac (7211496224969) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7211496224969 : Int) * 1099511627776 = (7211496224969 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F04AtanValue.hi))) = q11EdgeS001G005082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G005082F04.l.lo = N3.frac (4248655127311) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4248655127311 : Int) * 2199023255552 = (4248655127311 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F04LogValue.lo) = q11EdgeS001G005082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G005082F04.l.hi = N3.frac (4248655127377) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4248655127377 : Int) * 2199023255552 = (4248655127377 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F04LogValue.hi) = q11EdgeS001G005082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G005082F04.a.lo = N3.frac (214298890597) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214298890597 : Int) * 137438953472 = (214298890597 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G005082F04AtanValue.lo = q11EdgeS001G005082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G005082F04.a.hi = N3.frac (857195562389) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (857195562389 : Int) * 549755813888 = (857195562389 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G005082F04AtanValue.hi = q11EdgeS001G005082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G005082F04_exact : edge (q11EdgeS001G005082X + frequencyEdge 4) q11EdgeS001G005082Y = q11EdgeS001G005082F04 := by
  rw [q11EdgeS001G005082F04U_exact]
  exact q11EdgeS001G005082F04AtU_exact

end Li2Lean.P0.Q11Data
end
