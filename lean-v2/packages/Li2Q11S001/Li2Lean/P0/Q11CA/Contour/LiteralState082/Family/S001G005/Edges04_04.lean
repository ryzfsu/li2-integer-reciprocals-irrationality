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
def q11EdgeS001G005082P04U : Rat := ((8276513891820158895331 : Rat) / 5006094321461720845000)
def q11EdgeS001G005082P04LogArgument : Rat := ((68660478357379124278063633699432566213599561 : Rat) / 25060980355371287241296828628707514025000000)
def q11EdgeS001G005082P04AtanArgument : Rat := ((8276513891820158895331 : Rat) / 399745113650000000000)
theorem q11EdgeS001G005082P04U_exact : q11EdgeS001G005082X - pinnedEdge 4 = q11EdgeS001G005082P04U := by
  have hBridge1 : q11EdgeS001G005082X = N3.frac (12031084632916449529081) (5006094321461720845000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031084632916449529081 : Int) * 32 - (24 : Int) * 5006094321461720845000) * (5006094321461720845000 : Int) = (8276513891820158895331 : Int) * 5006094321461720845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G005082X - pinnedEdge 4) = N3.frac (8276513891820158895331) (5006094321461720845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G005082P04U = N3.frac (8276513891820158895331) (5006094321461720845000) := rfl
  have hInt9 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8276513891820158895331 : Int) * 5006094321461720845000 = (8276513891820158895331 : Int) * 5006094321461720845000 := rfl
  have hBridge12 : (q11EdgeS001G005082X - pinnedEdge 4) = q11EdgeS001G005082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G005082P04LogArgument_exact : q11EdgeS001G005082P04U ^ 2 + q11EdgeS001G005082Y ^ 2 = q11EdgeS001G005082P04LogArgument := by
  have hBridge1 : q11EdgeS001G005082P04U = N3.frac (8276513891820158895331) (5006094321461720845000) := rfl
  have hInt2 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8276513891820158895331 : Int) * (8276513891820158895331 : Int) * (25060980355371287241296828628707514025000000 : Int) = (68500682201492072861741133699432566213599561 : Int) * 5006094321461720845000 * 5006094321461720845000 := rfl
  have hBridge6 : (q11EdgeS001G005082P04U * q11EdgeS001G005082P04U) = N3.frac (68500682201492072861741133699432566213599561) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P04U ^ 2) = (q11EdgeS001G005082P04U * q11EdgeS001G005082P04U) := pow_two q11EdgeS001G005082P04U
  have hBridge8 : (q11EdgeS001G005082P04U ^ 2) = N3.frac (68500682201492072861741133699432566213599561) (25060980355371287241296828628707514025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68500682201492072861741133699432566213599561 : Int) * 1002439214214851489651873145148300561 + (6391846235482056652900000000000000 : Int) * 25060980355371287241296828628707514025000000) * (25060980355371287241296828628707514025000000 : Int) = (68660478357379124278063633699432566213599561 : Int) * 25060980355371287241296828628707514025000000 * 1002439214214851489651873145148300561 := rfl
  have hBridge21 : ((q11EdgeS001G005082P04U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = N3.frac (68660478357379124278063633699432566213599561) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G005082P04LogArgument = N3.frac (68660478357379124278063633699432566213599561) (25060980355371287241296828628707514025000000) := rfl
  have hInt23 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68660478357379124278063633699432566213599561 : Int) * 25060980355371287241296828628707514025000000 = (68660478357379124278063633699432566213599561 : Int) * 25060980355371287241296828628707514025000000 := rfl
  have hBridge26 : ((q11EdgeS001G005082P04U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = q11EdgeS001G005082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G005082P04AtanArgument_exact : q11EdgeS001G005082P04U / q11EdgeS001G005082Y = q11EdgeS001G005082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G005082P04U = N3.frac (8276513891820158895331) (5006094321461720845000) := rfl
  have hBridge2 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79949022730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8276513891820158895331 : Int) * 1001218864292344169 * (399745113650000000000 : Int) = (8276513891820158895331 : Int) * 5006094321461720845000 * (79949022730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G005082P04U / q11EdgeS001G005082Y) = N3.frac (8276513891820158895331) (399745113650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G005082P04AtanArgument = N3.frac (8276513891820158895331) (399745113650000000000) := rfl
  have hInt10 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8276513891820158895331 : Int) * 399745113650000000000 = (8276513891820158895331 : Int) * 399745113650000000000 := rfl
  have hBridge13 : (q11EdgeS001G005082P04U / q11EdgeS001G005082Y) = q11EdgeS001G005082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G005082P04LogK : Int := 2
def q11EdgeS001G005082P04LogDown : Rat := ((94136623513 : Rat) / 137438953472)
def q11EdgeS001G005082P04LogUp : Rat := ((753092988105 : Rat) / 1099511627776)
def q11EdgeS001G005082P04LogY : Rat := ((-43302329959 : Rat) / 231575576985)
theorem q11EdgeS001G005082P04LogK_exact : logRed q11EdgeS001G005082P04LogArgument = q11EdgeS001G005082P04LogK := by
  have hBridge1 : q11EdgeS001G005082P04LogArgument = N3.frac (68660478357379124278063633699432566213599561) (25060980355371287241296828628707514025000000) := rfl
  have hInt2 : (25060980355371287241296828628707514025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3264338135938324445624240275880463448138041 : Int) * 68660478357379124278063633699432566213599561 + (-8943425786043638572451501135747904481283033 : Int) * 25060980355371287241296828628707514025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G005082P04LogArgument.num = (68660478357379124278063633699432566213599561 : Int) ∧ q11EdgeS001G005082P04LogArgument.den = (25060980355371287241296828628707514025000000 : Nat) := N3.canonical hInt2 (3264338135938324445624240275880463448138041) (-8943425786043638572451501135747904481283033) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68660478357379124278063633699432566213599561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68660478357379124278063633699432566213599561 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68660478357379124278063633699432566213599561 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25060980355371287241296828628707514025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25060980355371287241296828628707514025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25060980355371287241296828628707514025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50121960710742574482593657257415028050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68660478357379124278063633699432566213599561 : Int) * 1 * (50121960710742574482593657257415028050000000 : Int) = (68660478357379124278063633699432566213599561 : Int) * 25060980355371287241296828628707514025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G005082P04LogArgument / pow2z (1 : Int)) = N3.frac (68660478357379124278063633699432566213599561) (50121960710742574482593657257415028050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50121960710742574482593657257415028050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50121960710742574482593657257415028049999999 rfl
  have hInt41 : (4 : Int) * 50121960710742574482593657257415028050000000 < (68660478357379124278063633699432566213599561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5493592229167074903816272068637586440798682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G005082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G005082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G005082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68660478357379124278063633699432566213599561 : Int) - (Nat.log2 25060980355371287241296828628707514025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G005082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G005082P04LogDown_exact : rdn (q11EdgeS001G005082P04LogArgument / pow2z q11EdgeS001G005082P04LogK) = q11EdgeS001G005082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G005082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G005082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P04LogArgument = N3.frac (68660478357379124278063633699432566213599561) (25060980355371287241296828628707514025000000) := rfl
  have hInt10 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100243921421485148965187314514830056100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68660478357379124278063633699432566213599561 : Int) * 1 * (100243921421485148965187314514830056100000000 : Int) = (68660478357379124278063633699432566213599561 : Int) * 25060980355371287241296828628707514025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P04LogArgument / pow2z q11EdgeS001G005082P04LogK) = N3.frac (68660478357379124278063633699432566213599561) (100243921421485148965187314514830056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100243921421485148965187314514830056100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753092988104 : Int) * 100243921421485148965187314514830056100000000 ≤ (68660478357379124278063633699432566213599561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31913536482668578123891634960801588949006336 rfl
  have hInt18 : (68660478357379124278063633699432566213599561 : Int) * 1099511627776 < ((753092988104 : Int)+1) * 100243921421485148965187314514830056100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68330384938816570841295679554028467150993663 rfl
  have hBridge19 : (rdn (q11EdgeS001G005082P04LogArgument / pow2z q11EdgeS001G005082P04LogK)) = N3.frac (753092988104) 1099511627776 := root129_rdn_cert (753092988104 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082P04LogDown = N3.frac (94136623513) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753092988104 : Int) * 137438953472 = (94136623513 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G005082P04LogArgument / pow2z q11EdgeS001G005082P04LogK)) = q11EdgeS001G005082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082P04LogUp_exact : rup (q11EdgeS001G005082P04LogArgument / pow2z q11EdgeS001G005082P04LogK) = q11EdgeS001G005082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G005082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G005082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P04LogArgument = N3.frac (68660478357379124278063633699432566213599561) (25060980355371287241296828628707514025000000) := rfl
  have hInt10 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100243921421485148965187314514830056100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68660478357379124278063633699432566213599561 : Int) * 1 * (100243921421485148965187314514830056100000000 : Int) = (68660478357379124278063633699432566213599561 : Int) * 25060980355371287241296828628707514025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P04LogArgument / pow2z q11EdgeS001G005082P04LogK) = N3.frac (68660478357379124278063633699432566213599561) (100243921421485148965187314514830056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100243921421485148965187314514830056100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753092988105 : Int)-1) * 100243921421485148965187314514830056100000000 < (68660478357379124278063633699432566213599561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31913536482668578123891634960801588949006335 rfl
  have hInt18 : (68660478357379124278063633699432566213599561 : Int) * 1099511627776 ≤ (753092988105 : Int) * 100243921421485148965187314514830056100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68330384938816570841295679554028467150993664 rfl
  have hBridge19 : (rup (q11EdgeS001G005082P04LogArgument / pow2z q11EdgeS001G005082P04LogK)) = N3.frac (753092988105) 1099511627776 := root129_rup_cert (753092988105 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082P04LogUp = N3.frac (753092988105) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753092988105 : Int) * 1099511627776 = (753092988105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G005082P04LogArgument / pow2z q11EdgeS001G005082P04LogK)) = q11EdgeS001G005082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082P04LogY_exact : logCoordinate q11EdgeS001G005082P04LogDown = q11EdgeS001G005082P04LogY := by
  have hBridge1 : q11EdgeS001G005082P04LogDown = N3.frac (94136623513) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((94136623513 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-43302329959 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G005082P04LogDown - (1 : Rat)) = N3.frac (-43302329959) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((94136623513 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (231575576985 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G005082P04LogDown + (1 : Rat)) = N3.frac (231575576985) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-43302329959 : Int) * 137438953472 * (231575576985 : Int) = (-43302329959 : Int) * 137438953472 * (231575576985 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G005082P04LogDown - (1 : Rat)) / (q11EdgeS001G005082P04LogDown + (1 : Rat))) = N3.frac (-43302329959) (231575576985) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G005082P04LogDown = ((q11EdgeS001G005082P04LogDown - (1 : Rat)) / (q11EdgeS001G005082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G005082P04LogDown = N3.frac (-43302329959) (231575576985) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G005082P04LogY = N3.frac (-43302329959) (231575576985) := rfl
  have hInt23 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-43302329959 : Int) * 231575576985 = (-43302329959 : Int) * 231575576985 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G005082P04LogDown = q11EdgeS001G005082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G005082P04LogH0 : Rat := ((4936968485424693350354405448784561265583069142959692577148923112241076498773058971282650834856932228301359440900676 : Rat) / 4878881086379899133954472679590184380604386822183065714639084210934159313377264475640539324033645472469214248046875)
def q11EdgeS001G005082P04LogH1 : Rat := ((30978429785751719306016518662121735002488439810712969226994231269007211790177879757789598521 : Rat) / 90977651873661955431885000584662359065592151784474935559042546782859468982751987410066796875)
def q11EdgeS001G005082P04LogH2 : Rat := ((348007406819745015276867122318729452785801863055198204334415223786016 : Rat) / 1696481835466636074872581721511729806081674530712369417810353481546875)
def q11EdgeS001G005082P04LogH3 : Rat := ((32519623166866239155717402984981456361455703127 : Rat) / 221442891870350613829991553715964462197262398125)
def q11EdgeS001G005082P04LogH4 : Rat := ((67419505826021695451956 : Rat) / 589899726415292278592475)
def q11EdgeS001G005082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082P04LogP1 : Rat := ((1875091779878108941681 : Rat) / 53627247855935661690225)
def q11EdgeS001G005082P04LogP2 : Rat := ((3515969182966454556995942394458125859105761 : Rat) / 2875881712601956023766124074233304703860550625)
def q11EdgeS001G005082P04LogP3 : Rat := ((6592764913285149750837862183374493628765390680248877708760124241 : Rat) / 154225621406057824988416520137429982371061320973851765255486680140625)
def q11EdgeS001G005082P04LogP4 : Rat := ((12362039295569798001336426326662339486453370537902342774546307921845059578958583389121 : Rat) / 8270695624878359584716818234969305369599286525861357778094776980259951725704726128187890625)
def q11EdgeS001G005082P04LogP5 : Rat := ((23179958265653096595848294093184199625295890281950597080584604350541601362447752822164458252211027518852401 : Rat) / 443534644216354466723133879962744034600398802016642337694462200994014483034296770512776302184876861133564931640625)
def q11EdgeS001G005082P04LogP6 : Rat := ((43464549201843748113630410689364761954682425438531167641907923630426386111257174545406608581037119709324636982368428117755826081 : Rat) / 23785542298084681606378668484031788472673185781034797503981490421901337785744358644218709904381012679523730093149652635528028769775390625)
theorem q11EdgeS001G005082P04LogH6_exact : hsum (q11EdgeS001G005082P04LogY ^ 2) 6 0 = q11EdgeS001G005082P04LogH6 := by
  have hBridge1 : q11EdgeS001G005082P04LogY = N3.frac (-43302329959) (231575576985) := rfl
  have hInt2 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43302329959 : Int) * (-43302329959 : Int) * (53627247855935661690225 : Int) = (1875091779878108941681 : Int) * 231575576985 * 231575576985 := rfl
  have hBridge6 : (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) = N3.frac (1875091779878108941681) (53627247855935661690225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P04LogY ^ 2) = (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) := pow_two q11EdgeS001G005082P04LogY
  have hBridge8 : (q11EdgeS001G005082P04LogY ^ 2) = N3.frac (1875091779878108941681) (53627247855935661690225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G005082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G005082P04LogH5_exact : hsum (q11EdgeS001G005082P04LogY ^ 2) 5 1 = q11EdgeS001G005082P04LogH5 := by
  have hBridge1 : q11EdgeS001G005082P04LogY = N3.frac (-43302329959) (231575576985) := rfl
  have hInt2 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43302329959 : Int) * (-43302329959 : Int) * (53627247855935661690225 : Int) = (1875091779878108941681 : Int) * 231575576985 * 231575576985 := rfl
  have hBridge6 : (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) = N3.frac (1875091779878108941681) (53627247855935661690225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P04LogY ^ 2) = (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) := pow_two q11EdgeS001G005082P04LogY
  have hBridge8 : (q11EdgeS001G005082P04LogY ^ 2) = N3.frac (1875091779878108941681) (53627247855935661690225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1875091779878108941681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 53627247855935661690225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G005082P04LogY ^ 2) * q11EdgeS001G005082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082P04LogY ^ 2) * q11EdgeS001G005082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082P04LogY ^ 2) * q11EdgeS001G005082P04LogH6)) = q11EdgeS001G005082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P04LogY ^ 2) 5 0 q11EdgeS001G005082P04LogH6 q11EdgeS001G005082P04LogH5 q11EdgeS001G005082P04LogH6_exact hBridge32
theorem q11EdgeS001G005082P04LogH4_exact : hsum (q11EdgeS001G005082P04LogY ^ 2) 4 2 = q11EdgeS001G005082P04LogH4 := by
  have hBridge1 : q11EdgeS001G005082P04LogY = N3.frac (-43302329959) (231575576985) := rfl
  have hInt2 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43302329959 : Int) * (-43302329959 : Int) * (53627247855935661690225 : Int) = (1875091779878108941681 : Int) * 231575576985 * 231575576985 := rfl
  have hBridge6 : (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) = N3.frac (1875091779878108941681) (53627247855935661690225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P04LogY ^ 2) = (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) := pow_two q11EdgeS001G005082P04LogY
  have hBridge8 : (q11EdgeS001G005082P04LogY ^ 2) = N3.frac (1875091779878108941681) (53627247855935661690225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P04LogH4 = N3.frac (67419505826021695451956) (589899726415292278592475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (589899726415292278592475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1875091779878108941681 : Int) * (1 : Int) * (589899726415292278592475 : Int) = (1875091779878108941681 : Int) * 53627247855935661690225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G005082P04LogY ^ 2) * q11EdgeS001G005082P04LogH5) = N3.frac (1875091779878108941681) (589899726415292278592475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (589899726415292278592475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (589899726415292278592475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 589899726415292278592475 + (1875091779878108941681 : Int) * 9) * (589899726415292278592475 : Int) = (67419505826021695451956 : Int) * 9 * 589899726415292278592475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082P04LogY ^ 2) * q11EdgeS001G005082P04LogH5)) = N3.frac (67419505826021695451956) (589899726415292278592475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (589899726415292278592475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (589899726415292278592475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67419505826021695451956 : Int) * 589899726415292278592475 = (67419505826021695451956 : Int) * 589899726415292278592475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082P04LogY ^ 2) * q11EdgeS001G005082P04LogH5)) = q11EdgeS001G005082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P04LogY ^ 2) 4 1 q11EdgeS001G005082P04LogH5 q11EdgeS001G005082P04LogH4 q11EdgeS001G005082P04LogH5_exact hBridge32
theorem q11EdgeS001G005082P04LogH3_exact : hsum (q11EdgeS001G005082P04LogY ^ 2) 3 3 = q11EdgeS001G005082P04LogH3 := by
  have hBridge1 : q11EdgeS001G005082P04LogY = N3.frac (-43302329959) (231575576985) := rfl
  have hInt2 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43302329959 : Int) * (-43302329959 : Int) * (53627247855935661690225 : Int) = (1875091779878108941681 : Int) * 231575576985 * 231575576985 := rfl
  have hBridge6 : (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) = N3.frac (1875091779878108941681) (53627247855935661690225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P04LogY ^ 2) = (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) := pow_two q11EdgeS001G005082P04LogY
  have hBridge8 : (q11EdgeS001G005082P04LogY ^ 2) = N3.frac (1875091779878108941681) (53627247855935661690225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P04LogH3 = N3.frac (32519623166866239155717402984981456361455703127) (221442891870350613829991553715964462197262398125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P04LogH4 = N3.frac (67419505826021695451956) (589899726415292278592475) := rfl
  have hInt19 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (589899726415292278592475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31634698838621516261427364816566351742466056875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1875091779878108941681 : Int) * (67419505826021695451956 : Int) * (31634698838621516261427364816566351742466056875 : Int) = (126417761177817556327148309773586374141378036 : Int) * 53627247855935661690225 * 589899726415292278592475 := rfl
  have hBridge23 : ((q11EdgeS001G005082P04LogY ^ 2) * q11EdgeS001G005082P04LogH4) = N3.frac (126417761177817556327148309773586374141378036) (31634698838621516261427364816566351742466056875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31634698838621516261427364816566351742466056875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (221442891870350613829991553715964462197262398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31634698838621516261427364816566351742466056875 + (126417761177817556327148309773586374141378036 : Int) * 7) * (221442891870350613829991553715964462197262398125 : Int) = (32519623166866239155717402984981456361455703127 : Int) * 7 * 31634698838621516261427364816566351742466056875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082P04LogY ^ 2) * q11EdgeS001G005082P04LogH4)) = N3.frac (32519623166866239155717402984981456361455703127) (221442891870350613829991553715964462197262398125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (221442891870350613829991553715964462197262398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (221442891870350613829991553715964462197262398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32519623166866239155717402984981456361455703127 : Int) * 221442891870350613829991553715964462197262398125 = (32519623166866239155717402984981456361455703127 : Int) * 221442891870350613829991553715964462197262398125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082P04LogY ^ 2) * q11EdgeS001G005082P04LogH4)) = q11EdgeS001G005082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P04LogY ^ 2) 3 2 q11EdgeS001G005082P04LogH4 q11EdgeS001G005082P04LogH3 q11EdgeS001G005082P04LogH4_exact hBridge32
theorem q11EdgeS001G005082P04LogH2_exact : hsum (q11EdgeS001G005082P04LogY ^ 2) 2 4 = q11EdgeS001G005082P04LogH2 := by
  have hBridge1 : q11EdgeS001G005082P04LogY = N3.frac (-43302329959) (231575576985) := rfl
  have hInt2 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43302329959 : Int) * (-43302329959 : Int) * (53627247855935661690225 : Int) = (1875091779878108941681 : Int) * 231575576985 * 231575576985 := rfl
  have hBridge6 : (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) = N3.frac (1875091779878108941681) (53627247855935661690225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P04LogY ^ 2) = (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) := pow_two q11EdgeS001G005082P04LogY
  have hBridge8 : (q11EdgeS001G005082P04LogY ^ 2) = N3.frac (1875091779878108941681) (53627247855935661690225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P04LogH2 = N3.frac (348007406819745015276867122318729452785801863055198204334415223786016) (1696481835466636074872581721511729806081674530712369417810353481546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P04LogH3 = N3.frac (32519623166866239155717402984981456361455703127) (221442891870350613829991553715964462197262398125) := rfl
  have hInt19 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (221442891870350613829991553715964462197262398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1696481835466636074872581721511729806081674530712369417810353481546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1875091779878108941681 : Int) * (32519623166866239155717402984981456361455703127 : Int) * (1696481835466636074872581721511729806081674530712369417810353481546875 : Int) = (8711039726417800302350778016383491569466956912724320772344527476641 : Int) * 53627247855935661690225 * 221442891870350613829991553715964462197262398125 := rfl
  have hBridge23 : ((q11EdgeS001G005082P04LogY ^ 2) * q11EdgeS001G005082P04LogH3) = N3.frac (8711039726417800302350778016383491569466956912724320772344527476641) (1696481835466636074872581721511729806081674530712369417810353481546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1696481835466636074872581721511729806081674530712369417810353481546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1696481835466636074872581721511729806081674530712369417810353481546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1696481835466636074872581721511729806081674530712369417810353481546875 + (8711039726417800302350778016383491569466956912724320772344527476641 : Int) * 5) * (1696481835466636074872581721511729806081674530712369417810353481546875 : Int) = (348007406819745015276867122318729452785801863055198204334415223786016 : Int) * 5 * 1696481835466636074872581721511729806081674530712369417810353481546875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082P04LogY ^ 2) * q11EdgeS001G005082P04LogH3)) = N3.frac (348007406819745015276867122318729452785801863055198204334415223786016) (1696481835466636074872581721511729806081674530712369417810353481546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1696481835466636074872581721511729806081674530712369417810353481546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1696481835466636074872581721511729806081674530712369417810353481546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (348007406819745015276867122318729452785801863055198204334415223786016 : Int) * 1696481835466636074872581721511729806081674530712369417810353481546875 = (348007406819745015276867122318729452785801863055198204334415223786016 : Int) * 1696481835466636074872581721511729806081674530712369417810353481546875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082P04LogY ^ 2) * q11EdgeS001G005082P04LogH3)) = q11EdgeS001G005082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P04LogY ^ 2) 2 3 q11EdgeS001G005082P04LogH3 q11EdgeS001G005082P04LogH2 q11EdgeS001G005082P04LogH3_exact hBridge32
theorem q11EdgeS001G005082P04LogH1_exact : hsum (q11EdgeS001G005082P04LogY ^ 2) 1 5 = q11EdgeS001G005082P04LogH1 := by
  have hBridge1 : q11EdgeS001G005082P04LogY = N3.frac (-43302329959) (231575576985) := rfl
  have hInt2 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43302329959 : Int) * (-43302329959 : Int) * (53627247855935661690225 : Int) = (1875091779878108941681 : Int) * 231575576985 * 231575576985 := rfl
  have hBridge6 : (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) = N3.frac (1875091779878108941681) (53627247855935661690225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P04LogY ^ 2) = (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) := pow_two q11EdgeS001G005082P04LogY
  have hBridge8 : (q11EdgeS001G005082P04LogY ^ 2) = N3.frac (1875091779878108941681) (53627247855935661690225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P04LogH1 = N3.frac (30978429785751719306016518662121735002488439810712969226994231269007211790177879757789598521) (90977651873661955431885000584662359065592151784474935559042546782859468982751987410066796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P04LogH2 = N3.frac (348007406819745015276867122318729452785801863055198204334415223786016) (1696481835466636074872581721511729806081674530712369417810353481546875) := rfl
  have hInt19 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1696481835466636074872581721511729806081674530712369417810353481546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90977651873661955431885000584662359065592151784474935559042546782859468982751987410066796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1875091779878108941681 : Int) * (348007406819745015276867122318729452785801863055198204334415223786016 : Int) * (90977651873661955431885000584662359065592151784474935559042546782859468982751987410066796875 : Int) = (652545827864400828721518467234281980624389215887990707313382341387388795927217287767332896 : Int) * 53627247855935661690225 * 1696481835466636074872581721511729806081674530712369417810353481546875 := rfl
  have hBridge23 : ((q11EdgeS001G005082P04LogY ^ 2) * q11EdgeS001G005082P04LogH2) = N3.frac (652545827864400828721518467234281980624389215887990707313382341387388795927217287767332896) (90977651873661955431885000584662359065592151784474935559042546782859468982751987410066796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90977651873661955431885000584662359065592151784474935559042546782859468982751987410066796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90977651873661955431885000584662359065592151784474935559042546782859468982751987410066796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 90977651873661955431885000584662359065592151784474935559042546782859468982751987410066796875 + (652545827864400828721518467234281980624389215887990707313382341387388795927217287767332896 : Int) * 3) * (90977651873661955431885000584662359065592151784474935559042546782859468982751987410066796875 : Int) = (30978429785751719306016518662121735002488439810712969226994231269007211790177879757789598521 : Int) * 3 * 90977651873661955431885000584662359065592151784474935559042546782859468982751987410066796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082P04LogY ^ 2) * q11EdgeS001G005082P04LogH2)) = N3.frac (30978429785751719306016518662121735002488439810712969226994231269007211790177879757789598521) (90977651873661955431885000584662359065592151784474935559042546782859468982751987410066796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90977651873661955431885000584662359065592151784474935559042546782859468982751987410066796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90977651873661955431885000584662359065592151784474935559042546782859468982751987410066796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30978429785751719306016518662121735002488439810712969226994231269007211790177879757789598521 : Int) * 90977651873661955431885000584662359065592151784474935559042546782859468982751987410066796875 = (30978429785751719306016518662121735002488439810712969226994231269007211790177879757789598521 : Int) * 90977651873661955431885000584662359065592151784474935559042546782859468982751987410066796875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082P04LogY ^ 2) * q11EdgeS001G005082P04LogH2)) = q11EdgeS001G005082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P04LogY ^ 2) 1 4 q11EdgeS001G005082P04LogH2 q11EdgeS001G005082P04LogH1 q11EdgeS001G005082P04LogH2_exact hBridge32
theorem q11EdgeS001G005082P04LogH0_exact : hsum (q11EdgeS001G005082P04LogY ^ 2) 0 6 = q11EdgeS001G005082P04LogH0 := by
  have hBridge1 : q11EdgeS001G005082P04LogY = N3.frac (-43302329959) (231575576985) := rfl
  have hInt2 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43302329959 : Int) * (-43302329959 : Int) * (53627247855935661690225 : Int) = (1875091779878108941681 : Int) * 231575576985 * 231575576985 := rfl
  have hBridge6 : (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) = N3.frac (1875091779878108941681) (53627247855935661690225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P04LogY ^ 2) = (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) := pow_two q11EdgeS001G005082P04LogY
  have hBridge8 : (q11EdgeS001G005082P04LogY ^ 2) = N3.frac (1875091779878108941681) (53627247855935661690225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P04LogH0 = N3.frac (4936968485424693350354405448784561265583069142959692577148923112241076498773058971282650834856932228301359440900676) (4878881086379899133954472679590184380604386822183065714639084210934159313377264475640539324033645472469214248046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P04LogH1 = N3.frac (30978429785751719306016518662121735002488439810712969226994231269007211790177879757789598521) (90977651873661955431885000584662359065592151784474935559042546782859468982751987410066796875) := rfl
  have hInt19 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90977651873661955431885000584662359065592151784474935559042546782859468982751987410066796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4878881086379899133954472679590184380604386822183065714639084210934159313377264475640539324033645472469214248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1875091779878108941681 : Int) * (30978429785751719306016518662121735002488439810712969226994231269007211790177879757789598521 : Int) * (4878881086379899133954472679590184380604386822183065714639084210934159313377264475640539324033645472469214248046875 : Int) = (58087399044794216399932769194376884978682320776626862509838901306917185395794495642111510823286755832145192853801 : Int) * 53627247855935661690225 * 90977651873661955431885000584662359065592151784474935559042546782859468982751987410066796875 := rfl
  have hBridge23 : ((q11EdgeS001G005082P04LogY ^ 2) * q11EdgeS001G005082P04LogH1) = N3.frac (58087399044794216399932769194376884978682320776626862509838901306917185395794495642111510823286755832145192853801) (4878881086379899133954472679590184380604386822183065714639084210934159313377264475640539324033645472469214248046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4878881086379899133954472679590184380604386822183065714639084210934159313377264475640539324033645472469214248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4878881086379899133954472679590184380604386822183065714639084210934159313377264475640539324033645472469214248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4878881086379899133954472679590184380604386822183065714639084210934159313377264475640539324033645472469214248046875 + (58087399044794216399932769194376884978682320776626862509838901306917185395794495642111510823286755832145192853801 : Int) * 1) * (4878881086379899133954472679590184380604386822183065714639084210934159313377264475640539324033645472469214248046875 : Int) = (4936968485424693350354405448784561265583069142959692577148923112241076498773058971282650834856932228301359440900676 : Int) * 1 * 4878881086379899133954472679590184380604386822183065714639084210934159313377264475640539324033645472469214248046875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082P04LogY ^ 2) * q11EdgeS001G005082P04LogH1)) = N3.frac (4936968485424693350354405448784561265583069142959692577148923112241076498773058971282650834856932228301359440900676) (4878881086379899133954472679590184380604386822183065714639084210934159313377264475640539324033645472469214248046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4878881086379899133954472679590184380604386822183065714639084210934159313377264475640539324033645472469214248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4878881086379899133954472679590184380604386822183065714639084210934159313377264475640539324033645472469214248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4936968485424693350354405448784561265583069142959692577148923112241076498773058971282650834856932228301359440900676 : Int) * 4878881086379899133954472679590184380604386822183065714639084210934159313377264475640539324033645472469214248046875 = (4936968485424693350354405448784561265583069142959692577148923112241076498773058971282650834856932228301359440900676 : Int) * 4878881086379899133954472679590184380604386822183065714639084210934159313377264475640539324033645472469214248046875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082P04LogY ^ 2) * q11EdgeS001G005082P04LogH1)) = q11EdgeS001G005082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P04LogY ^ 2) 0 5 q11EdgeS001G005082P04LogH1 q11EdgeS001G005082P04LogH0 q11EdgeS001G005082P04LogH1_exact hBridge32
theorem q11EdgeS001G005082P04LogP0_exact : (q11EdgeS001G005082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G005082P04LogP0 := by
  have hBridge1 : q11EdgeS001G005082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G005082P04LogP1_exact : (q11EdgeS001G005082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G005082P04LogP1 := by
  have hBridge1 : q11EdgeS001G005082P04LogP1 = N3.frac (1875091779878108941681) (53627247855935661690225) := rfl
  have hBridge2 : q11EdgeS001G005082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082P04LogY = N3.frac (-43302329959) (231575576985) := rfl
  have hInt4 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43302329959 : Int) * (-43302329959 : Int) * (53627247855935661690225 : Int) = (1875091779878108941681 : Int) * 231575576985 * 231575576985 := rfl
  have hBridge8 : (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) = N3.frac (1875091779878108941681) (53627247855935661690225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P04LogY ^ 2) = (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) := pow_two q11EdgeS001G005082P04LogY
  have hBridge10 : (q11EdgeS001G005082P04LogY ^ 2) = N3.frac (1875091779878108941681) (53627247855935661690225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1875091779878108941681 : Int) * (53627247855935661690225 : Int) = (1875091779878108941681 : Int) * 1 * 53627247855935661690225 := rfl
  have hBridge15 : (q11EdgeS001G005082P04LogP0 * (q11EdgeS001G005082P04LogY ^ 2)) = N3.frac (1875091779878108941681) (53627247855935661690225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1875091779878108941681 : Int) * 53627247855935661690225 = (1875091779878108941681 : Int) * 53627247855935661690225 := rfl
  have hBridge19 : (q11EdgeS001G005082P04LogP0 * (q11EdgeS001G005082P04LogY ^ 2)) = q11EdgeS001G005082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P04LogY ^ 2) 0 q11EdgeS001G005082P04LogP0 q11EdgeS001G005082P04LogP1 q11EdgeS001G005082P04LogP0_exact hBridge19
theorem q11EdgeS001G005082P04LogP2_exact : (q11EdgeS001G005082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G005082P04LogP2 := by
  have hBridge1 : q11EdgeS001G005082P04LogP2 = N3.frac (3515969182966454556995942394458125859105761) (2875881712601956023766124074233304703860550625) := rfl
  have hBridge2 : q11EdgeS001G005082P04LogP1 = N3.frac (1875091779878108941681) (53627247855935661690225) := rfl
  have hBridge3 : q11EdgeS001G005082P04LogY = N3.frac (-43302329959) (231575576985) := rfl
  have hInt4 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43302329959 : Int) * (-43302329959 : Int) * (53627247855935661690225 : Int) = (1875091779878108941681 : Int) * 231575576985 * 231575576985 := rfl
  have hBridge8 : (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) = N3.frac (1875091779878108941681) (53627247855935661690225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P04LogY ^ 2) = (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) := pow_two q11EdgeS001G005082P04LogY
  have hBridge10 : (q11EdgeS001G005082P04LogY ^ 2) = N3.frac (1875091779878108941681) (53627247855935661690225) := hBridge9.trans hBridge8
  have hInt11 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2875881712601956023766124074233304703860550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1875091779878108941681 : Int) * (1875091779878108941681 : Int) * (2875881712601956023766124074233304703860550625 : Int) = (3515969182966454556995942394458125859105761 : Int) * 53627247855935661690225 * 53627247855935661690225 := rfl
  have hBridge15 : (q11EdgeS001G005082P04LogP1 * (q11EdgeS001G005082P04LogY ^ 2)) = N3.frac (3515969182966454556995942394458125859105761) (2875881712601956023766124074233304703860550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2875881712601956023766124074233304703860550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2875881712601956023766124074233304703860550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3515969182966454556995942394458125859105761 : Int) * 2875881712601956023766124074233304703860550625 = (3515969182966454556995942394458125859105761 : Int) * 2875881712601956023766124074233304703860550625 := rfl
  have hBridge19 : (q11EdgeS001G005082P04LogP1 * (q11EdgeS001G005082P04LogY ^ 2)) = q11EdgeS001G005082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P04LogY ^ 2) 1 q11EdgeS001G005082P04LogP1 q11EdgeS001G005082P04LogP2 q11EdgeS001G005082P04LogP1_exact hBridge19
theorem q11EdgeS001G005082P04LogP3_exact : (q11EdgeS001G005082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G005082P04LogP3 := by
  have hBridge1 : q11EdgeS001G005082P04LogP3 = N3.frac (6592764913285149750837862183374493628765390680248877708760124241) (154225621406057824988416520137429982371061320973851765255486680140625) := rfl
  have hBridge2 : q11EdgeS001G005082P04LogP2 = N3.frac (3515969182966454556995942394458125859105761) (2875881712601956023766124074233304703860550625) := rfl
  have hBridge3 : q11EdgeS001G005082P04LogY = N3.frac (-43302329959) (231575576985) := rfl
  have hInt4 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43302329959 : Int) * (-43302329959 : Int) * (53627247855935661690225 : Int) = (1875091779878108941681 : Int) * 231575576985 * 231575576985 := rfl
  have hBridge8 : (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) = N3.frac (1875091779878108941681) (53627247855935661690225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P04LogY ^ 2) = (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) := pow_two q11EdgeS001G005082P04LogY
  have hBridge10 : (q11EdgeS001G005082P04LogY ^ 2) = N3.frac (1875091779878108941681) (53627247855935661690225) := hBridge9.trans hBridge8
  have hInt11 : (2875881712601956023766124074233304703860550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (154225621406057824988416520137429982371061320973851765255486680140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3515969182966454556995942394458125859105761 : Int) * (1875091779878108941681 : Int) * (154225621406057824988416520137429982371061320973851765255486680140625 : Int) = (6592764913285149750837862183374493628765390680248877708760124241 : Int) * 2875881712601956023766124074233304703860550625 * 53627247855935661690225 := rfl
  have hBridge15 : (q11EdgeS001G005082P04LogP2 * (q11EdgeS001G005082P04LogY ^ 2)) = N3.frac (6592764913285149750837862183374493628765390680248877708760124241) (154225621406057824988416520137429982371061320973851765255486680140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (154225621406057824988416520137429982371061320973851765255486680140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (154225621406057824988416520137429982371061320973851765255486680140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6592764913285149750837862183374493628765390680248877708760124241 : Int) * 154225621406057824988416520137429982371061320973851765255486680140625 = (6592764913285149750837862183374493628765390680248877708760124241 : Int) * 154225621406057824988416520137429982371061320973851765255486680140625 := rfl
  have hBridge19 : (q11EdgeS001G005082P04LogP2 * (q11EdgeS001G005082P04LogY ^ 2)) = q11EdgeS001G005082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P04LogY ^ 2) 2 q11EdgeS001G005082P04LogP2 q11EdgeS001G005082P04LogP3 q11EdgeS001G005082P04LogP2_exact hBridge19
theorem q11EdgeS001G005082P04LogP4_exact : (q11EdgeS001G005082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G005082P04LogP4 := by
  have hBridge1 : q11EdgeS001G005082P04LogP4 = N3.frac (12362039295569798001336426326662339486453370537902342774546307921845059578958583389121) (8270695624878359584716818234969305369599286525861357778094776980259951725704726128187890625) := rfl
  have hBridge2 : q11EdgeS001G005082P04LogP3 = N3.frac (6592764913285149750837862183374493628765390680248877708760124241) (154225621406057824988416520137429982371061320973851765255486680140625) := rfl
  have hBridge3 : q11EdgeS001G005082P04LogY = N3.frac (-43302329959) (231575576985) := rfl
  have hInt4 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43302329959 : Int) * (-43302329959 : Int) * (53627247855935661690225 : Int) = (1875091779878108941681 : Int) * 231575576985 * 231575576985 := rfl
  have hBridge8 : (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) = N3.frac (1875091779878108941681) (53627247855935661690225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P04LogY ^ 2) = (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) := pow_two q11EdgeS001G005082P04LogY
  have hBridge10 : (q11EdgeS001G005082P04LogY ^ 2) = N3.frac (1875091779878108941681) (53627247855935661690225) := hBridge9.trans hBridge8
  have hInt11 : (154225621406057824988416520137429982371061320973851765255486680140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8270695624878359584716818234969305369599286525861357778094776980259951725704726128187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6592764913285149750837862183374493628765390680248877708760124241 : Int) * (1875091779878108941681 : Int) * (8270695624878359584716818234969305369599286525861357778094776980259951725704726128187890625 : Int) = (12362039295569798001336426326662339486453370537902342774546307921845059578958583389121 : Int) * 154225621406057824988416520137429982371061320973851765255486680140625 * 53627247855935661690225 := rfl
  have hBridge15 : (q11EdgeS001G005082P04LogP3 * (q11EdgeS001G005082P04LogY ^ 2)) = N3.frac (12362039295569798001336426326662339486453370537902342774546307921845059578958583389121) (8270695624878359584716818234969305369599286525861357778094776980259951725704726128187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8270695624878359584716818234969305369599286525861357778094776980259951725704726128187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8270695624878359584716818234969305369599286525861357778094776980259951725704726128187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12362039295569798001336426326662339486453370537902342774546307921845059578958583389121 : Int) * 8270695624878359584716818234969305369599286525861357778094776980259951725704726128187890625 = (12362039295569798001336426326662339486453370537902342774546307921845059578958583389121 : Int) * 8270695624878359584716818234969305369599286525861357778094776980259951725704726128187890625 := rfl
  have hBridge19 : (q11EdgeS001G005082P04LogP3 * (q11EdgeS001G005082P04LogY ^ 2)) = q11EdgeS001G005082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P04LogY ^ 2) 3 q11EdgeS001G005082P04LogP3 q11EdgeS001G005082P04LogP4 q11EdgeS001G005082P04LogP3_exact hBridge19
theorem q11EdgeS001G005082P04LogP5_exact : (q11EdgeS001G005082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G005082P04LogP5 := by
  have hBridge1 : q11EdgeS001G005082P04LogP5 = N3.frac (23179958265653096595848294093184199625295890281950597080584604350541601362447752822164458252211027518852401) (443534644216354466723133879962744034600398802016642337694462200994014483034296770512776302184876861133564931640625) := rfl
  have hBridge2 : q11EdgeS001G005082P04LogP4 = N3.frac (12362039295569798001336426326662339486453370537902342774546307921845059578958583389121) (8270695624878359584716818234969305369599286525861357778094776980259951725704726128187890625) := rfl
  have hBridge3 : q11EdgeS001G005082P04LogY = N3.frac (-43302329959) (231575576985) := rfl
  have hInt4 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43302329959 : Int) * (-43302329959 : Int) * (53627247855935661690225 : Int) = (1875091779878108941681 : Int) * 231575576985 * 231575576985 := rfl
  have hBridge8 : (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) = N3.frac (1875091779878108941681) (53627247855935661690225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P04LogY ^ 2) = (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) := pow_two q11EdgeS001G005082P04LogY
  have hBridge10 : (q11EdgeS001G005082P04LogY ^ 2) = N3.frac (1875091779878108941681) (53627247855935661690225) := hBridge9.trans hBridge8
  have hInt11 : (8270695624878359584716818234969305369599286525861357778094776980259951725704726128187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (443534644216354466723133879962744034600398802016642337694462200994014483034296770512776302184876861133564931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12362039295569798001336426326662339486453370537902342774546307921845059578958583389121 : Int) * (1875091779878108941681 : Int) * (443534644216354466723133879962744034600398802016642337694462200994014483034296770512776302184876861133564931640625 : Int) = (23179958265653096595848294093184199625295890281950597080584604350541601362447752822164458252211027518852401 : Int) * 8270695624878359584716818234969305369599286525861357778094776980259951725704726128187890625 * 53627247855935661690225 := rfl
  have hBridge15 : (q11EdgeS001G005082P04LogP4 * (q11EdgeS001G005082P04LogY ^ 2)) = N3.frac (23179958265653096595848294093184199625295890281950597080584604350541601362447752822164458252211027518852401) (443534644216354466723133879962744034600398802016642337694462200994014483034296770512776302184876861133564931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (443534644216354466723133879962744034600398802016642337694462200994014483034296770512776302184876861133564931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (443534644216354466723133879962744034600398802016642337694462200994014483034296770512776302184876861133564931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23179958265653096595848294093184199625295890281950597080584604350541601362447752822164458252211027518852401 : Int) * 443534644216354466723133879962744034600398802016642337694462200994014483034296770512776302184876861133564931640625 = (23179958265653096595848294093184199625295890281950597080584604350541601362447752822164458252211027518852401 : Int) * 443534644216354466723133879962744034600398802016642337694462200994014483034296770512776302184876861133564931640625 := rfl
  have hBridge19 : (q11EdgeS001G005082P04LogP4 * (q11EdgeS001G005082P04LogY ^ 2)) = q11EdgeS001G005082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P04LogY ^ 2) 4 q11EdgeS001G005082P04LogP4 q11EdgeS001G005082P04LogP5 q11EdgeS001G005082P04LogP4_exact hBridge19
theorem q11EdgeS001G005082P04LogP6_exact : (q11EdgeS001G005082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G005082P04LogP6 := by
  have hBridge1 : q11EdgeS001G005082P04LogP6 = N3.frac (43464549201843748113630410689364761954682425438531167641907923630426386111257174545406608581037119709324636982368428117755826081) (23785542298084681606378668484031788472673185781034797503981490421901337785744358644218709904381012679523730093149652635528028769775390625) := rfl
  have hBridge2 : q11EdgeS001G005082P04LogP5 = N3.frac (23179958265653096595848294093184199625295890281950597080584604350541601362447752822164458252211027518852401) (443534644216354466723133879962744034600398802016642337694462200994014483034296770512776302184876861133564931640625) := rfl
  have hBridge3 : q11EdgeS001G005082P04LogY = N3.frac (-43302329959) (231575576985) := rfl
  have hInt4 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43302329959 : Int) * (-43302329959 : Int) * (53627247855935661690225 : Int) = (1875091779878108941681 : Int) * 231575576985 * 231575576985 := rfl
  have hBridge8 : (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) = N3.frac (1875091779878108941681) (53627247855935661690225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P04LogY ^ 2) = (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) := pow_two q11EdgeS001G005082P04LogY
  have hBridge10 : (q11EdgeS001G005082P04LogY ^ 2) = N3.frac (1875091779878108941681) (53627247855935661690225) := hBridge9.trans hBridge8
  have hInt11 : (443534644216354466723133879962744034600398802016642337694462200994014483034296770512776302184876861133564931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23785542298084681606378668484031788472673185781034797503981490421901337785744358644218709904381012679523730093149652635528028769775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23179958265653096595848294093184199625295890281950597080584604350541601362447752822164458252211027518852401 : Int) * (1875091779878108941681 : Int) * (23785542298084681606378668484031788472673185781034797503981490421901337785744358644218709904381012679523730093149652635528028769775390625 : Int) = (43464549201843748113630410689364761954682425438531167641907923630426386111257174545406608581037119709324636982368428117755826081 : Int) * 443534644216354466723133879962744034600398802016642337694462200994014483034296770512776302184876861133564931640625 * 53627247855935661690225 := rfl
  have hBridge15 : (q11EdgeS001G005082P04LogP5 * (q11EdgeS001G005082P04LogY ^ 2)) = N3.frac (43464549201843748113630410689364761954682425438531167641907923630426386111257174545406608581037119709324636982368428117755826081) (23785542298084681606378668484031788472673185781034797503981490421901337785744358644218709904381012679523730093149652635528028769775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23785542298084681606378668484031788472673185781034797503981490421901337785744358644218709904381012679523730093149652635528028769775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23785542298084681606378668484031788472673185781034797503981490421901337785744358644218709904381012679523730093149652635528028769775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43464549201843748113630410689364761954682425438531167641907923630426386111257174545406608581037119709324636982368428117755826081 : Int) * 23785542298084681606378668484031788472673185781034797503981490421901337785744358644218709904381012679523730093149652635528028769775390625 = (43464549201843748113630410689364761954682425438531167641907923630426386111257174545406608581037119709324636982368428117755826081 : Int) * 23785542298084681606378668484031788472673185781034797503981490421901337785744358644218709904381012679523730093149652635528028769775390625 := rfl
  have hBridge19 : (q11EdgeS001G005082P04LogP5 * (q11EdgeS001G005082P04LogY ^ 2)) = q11EdgeS001G005082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P04LogY ^ 2) 5 q11EdgeS001G005082P04LogP5 q11EdgeS001G005082P04LogP6 q11EdgeS001G005082P04LogP5_exact hBridge19
def q11EdgeS001G005082P04LogPositive : QI := ⟨((277038910563 : Rat) / 274877906944), ((1108155643811 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G005082P04LogPositive_exact : logPos q11EdgeS001G005082P04LogArgument q11EdgeS001G005082P04LogK = q11EdgeS001G005082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G005082P04LogArgument q11EdgeS001G005082P04LogK q11EdgeS001G005082P04LogDown q11EdgeS001G005082P04LogUp q11EdgeS001G005082P04LogY q11EdgeS001G005082P04LogH0 q11EdgeS001G005082P04LogP6 q11EdgeS001G005082P04LogPositive
    q11EdgeS001G005082P04LogDown_exact q11EdgeS001G005082P04LogUp_exact q11EdgeS001G005082P04LogY_exact q11EdgeS001G005082P04LogH0_exact q11EdgeS001G005082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P04LogDown = N3.frac (94136623513) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G005082P04LogUp = N3.frac (753092988105) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G005082P04LogY = N3.frac (-43302329959) (231575576985) := rfl
  have hBridge7 : q11EdgeS001G005082P04LogH0 = N3.frac (4936968485424693350354405448784561265583069142959692577148923112241076498773058971282650834856932228301359440900676) (4878881086379899133954472679590184380604386822183065714639084210934159313377264475640539324033645472469214248046875) := rfl
  have hBridge8 : q11EdgeS001G005082P04LogP6 = N3.frac (43464549201843748113630410689364761954682425438531167641907923630426386111257174545406608581037119709324636982368428117755826081) (23785542298084681606378668484031788472673185781034797503981490421901337785744358644218709904381012679523730093149652635528028769775390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (94136623513 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94136623512 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G005082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (231575576985 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231575576984 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-43302329959 : Int) * 1 < (0 : Int) * 231575576985 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43302329958 rfl
  have hBridge16 : q11EdgeS001G005082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G005082P04LogY) = N3.frac (43302329959) (231575576985) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-43302329959) (231575576985))
  have hInt18 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4878881086379899133954472679590184380604386822183065714639084210934159313377264475640539324033645472469214248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1129829702619628766851608815497515981280995721369174040163717287179081388841251449927401371419673327839991222141037987451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-43302329959 : Int) * (4936968485424693350354405448784561265583069142959692577148923112241076498773058971282650834856932228301359440900676 : Int) * (1129829702619628766851608815497515981280995721369174040163717287179081388841251449927401371419673327839991222141037987451171875 : Int) = (-213782238353044553703439654332536547427328690552351949812905732087784286503231458234246451903161697908406584598140832298152284 : Int) * 231575576985 * 4878881086379899133954472679590184380604386822183065714639084210934159313377264475640539324033645472469214248046875 := rfl
  have hBridge22 : (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogH0) = N3.frac (-213782238353044553703439654332536547427328690552351949812905732087784286503231458234246451903161697908406584598140832298152284) (1129829702619628766851608815497515981280995721369174040163717287179081388841251449927401371419673327839991222141037987451171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1129829702619628766851608815497515981280995721369174040163717287179081388841251449927401371419673327839991222141037987451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1129829702619628766851608815497515981280995721369174040163717287179081388841251449927401371419673327839991222141037987451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-213782238353044553703439654332536547427328690552351949812905732087784286503231458234246451903161697908406584598140832298152284 : Int) * (1129829702619628766851608815497515981280995721369174040163717287179081388841251449927401371419673327839991222141037987451171875 : Int) = (-427564476706089107406879308665073094854657381104703899625811464175568573006462916468492903806323395816813169196281664596304568 : Int) * 1 * 1129829702619628766851608815497515981280995721369174040163717287179081388841251449927401371419673327839991222141037987451171875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogH0)) = N3.frac (-427564476706089107406879308665073094854657381104703899625811464175568573006462916468492903806323395816813169196281664596304568) (1129829702619628766851608815497515981280995721369174040163717287179081388841251449927401371419673327839991222141037987451171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (23785542298084681606378668484031788472673185781034797503981490421901337785744358644218709904381012679523730093149652635528028769775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5508150681580083003387156810585696674640764902581231102347151479212053378477132160743720080639367190539308691320538605024729172500415812838134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43302329959 : Int) * (43464549201843748113630410689364761954682425438531167641907923630426386111257174545406608581037119709324636982368428117755826081 : Int) * (5508150681580083003387156810585696674640764902581231102347151479212053378477132160743720080639367190539308691320538605024729172500415812838134765625 : Int) = (1882116251057428071977707869047553574269148191397691893535440865341296543249593056471252792595230148080157599658411739659236087554079860679 : Int) * 231575576985 * 23785542298084681606378668484031788472673185781034797503981490421901337785744358644218709904381012679523730093149652635528028769775390625 := rfl
  have hBridge32 : ((-q11EdgeS001G005082P04LogY) * q11EdgeS001G005082P04LogP6) = N3.frac (1882116251057428071977707869047553574269148191397691893535440865341296543249593056471252792595230148080157599658411739659236087554079860679) (5508150681580083003387156810585696674640764902581231102347151479212053378477132160743720080639367190539308691320538605024729172500415812838134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (231575576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-43302329959 : Int) * (-43302329959 : Int) * (53627247855935661690225 : Int) = (1875091779878108941681 : Int) * 231575576985 * 231575576985 := rfl
  have hBridge37 : (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) = N3.frac (1875091779878108941681) (53627247855935661690225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G005082P04LogY ^ 2) = (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogY) := pow_two q11EdgeS001G005082P04LogY
  have hBridge39 : (q11EdgeS001G005082P04LogY ^ 2) = N3.frac (1875091779878108941681) (53627247855935661690225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 53627247855935661690225 - (1875091779878108941681 : Int) * 1) * (53627247855935661690225 : Int) = (51752156076057552748544 : Int) * 1 * 53627247855935661690225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G005082P04LogY ^ 2)) = N3.frac (51752156076057552748544) (53627247855935661690225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5508150681580083003387156810585696674640764902581231102347151479212053378477132160743720080639367190539308691320538605024729172500415812838134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (53627247855935661690225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5315556646303338073459662213074743099843506110228453627228917236305240797749146666370278679549029717954019899094980318244820609881499238400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (51752156076057552748544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1882116251057428071977707869047553574269148191397691893535440865341296543249593056471252792595230148080157599658411739659236087554079860679 : Int) * 53627247855935661690225 * (5315556646303338073459662213074743099843506110228453627228917236305240797749146666370278679549029717954019899094980318244820609881499238400000000000 : Int) = (1882116251057428071977707869047553574269148191397691893535440865341296543249593056471252792595230148080157599658411739659236087554079860679 : Int) * 5508150681580083003387156810585696674640764902581231102347151479212053378477132160743720080639367190539308691320538605024729172500415812838134765625 * (51752156076057552748544 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G005082P04LogY) * q11EdgeS001G005082P04LogP6) / ((1 : Rat) - (q11EdgeS001G005082P04LogY ^ 2))) = N3.frac (1882116251057428071977707869047553574269148191397691893535440865341296543249593056471252792595230148080157599658411739659236087554079860679) (5315556646303338073459662213074743099843506110228453627228917236305240797749146666370278679549029717954019899094980318244820609881499238400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5315556646303338073459662213074743099843506110228453627228917236305240797749146666370278679549029717954019899094980318244820609881499238400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2657778323151669036729831106537371549921753055114226813614458618152620398874573333185139339774514858977009949547490159122410304940749619200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1882116251057428071977707869047553574269148191397691893535440865341296543249593056471252792595230148080157599658411739659236087554079860679 : Int) * (2657778323151669036729831106537371549921753055114226813614458618152620398874573333185139339774514858977009949547490159122410304940749619200000000000 : Int) = (1882116251057428071977707869047553574269148191397691893535440865341296543249593056471252792595230148080157599658411739659236087554079860679 : Int) * 1 * 5315556646303338073459662213074743099843506110228453627228917236305240797749146666370278679549029717954019899094980318244820609881499238400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G005082P04LogY) * q11EdgeS001G005082P04LogP6) / ((1 : Rat) - (q11EdgeS001G005082P04LogY ^ 2)))) = N3.frac (1882116251057428071977707869047553574269148191397691893535440865341296543249593056471252792595230148080157599658411739659236087554079860679) (2657778323151669036729831106537371549921753055114226813614458618152620398874573333185139339774514858977009949547490159122410304940749619200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G005082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G005082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G005082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G005082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((753092988105 : Int) * 137438953472 - (94136623513 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS001G005082P04LogUp - q11EdgeS001G005082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753092988104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (94136623513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (753092988104 : Int) = (1 : Int) * 1099511627776 * (94136623513 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G005082P04LogUp - q11EdgeS001G005082P04LogDown) / q11EdgeS001G005082P04LogDown) = N3.frac (1) (753092988104) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1129829702619628766851608815497515981280995721369174040163717287179081388841251449927401371419673327839991222141037987451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2657778323151669036729831106537371549921753055114226813614458618152620398874573333185139339774514858977009949547490159122410304940749619200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5847112310933671880805628434382217409827856721251298989951808959935764877524061333007306547503932689749421889004478350069302670869649162240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-427564476706089107406879308665073094854657381104703899625811464175568573006462916468492903806323395816813169196281664596304568 : Int) * 2657778323151669036729831106537371549921753055114226813614458618152620398874573333185139339774514858977009949547490159122410304940749619200000000000 - (1882116251057428071977707869047553574269148191397691893535440865341296543249593056471252792595230148080157599658411739659236087554079860679 : Int) * 1129829702619628766851608815497515981280995721369174040163717287179081388841251449927401371419673327839991222141037987451171875) * (5847112310933671880805628434382217409827856721251298989951808959935764877524061333007306547503932689749421889004478350069302670869649162240000000000 : Int) = (-2212738357247795490016197569343166066666011746850085967843204715041454703666924232362511260296923634172851760581822060734427713369325795826349948393 : Int) * 1129829702619628766851608815497515981280995721369174040163717287179081388841251449927401371419673327839991222141037987451171875 * 2657778323151669036729831106537371549921753055114226813614458618152620398874573333185139339774514858977009949547490159122410304940749619200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082P04LogY) * q11EdgeS001G005082P04LogP6) / ((1 : Rat) - (q11EdgeS001G005082P04LogY ^ 2))))) = N3.frac (-2212738357247795490016197569343166066666011746850085967843204715041454703666924232362511260296923634172851760581822060734427713369325795826349948393) (5847112310933671880805628434382217409827856721251298989951808959935764877524061333007306547503932689749421889004478350069302670869649162240000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G005082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5847112310933671880805628434382217409827856721251298989951808959935764877524061333007306547503932689749421889004478350069302670869649162240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (285503530807308197304962325897569209464250816467348583493740671871863519410354557275747390014840463366670990674046794436977669476057088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2212738357247795490016197569343166066666011746850085967843204715041454703666924232362511260296923634172851760581822060734427713369325795826349948393 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 5847112310933671880805628434382217409827856721251298989951808959935764877524061333007306547503932689749421889004478350069302670869649162240000000000) * (285503530807308197304962325897569209464250816467348583493740671871863519410354557275747390014840463366670990674046794436977669476057088000000000000000000000 : Int) = (287748069738000312339777686153313082359507940150680128006576571415940067983934687473590962365496768123736367938368871991197397853841395890270871252755042267 : Int) * 5847112310933671880805628434382217409827856721251298989951808959935764877524061333007306547503932689749421889004478350069302670869649162240000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082P04LogY) * q11EdgeS001G005082P04LogP6) / ((1 : Rat) - (q11EdgeS001G005082P04LogY ^ 2))))) + ((q11EdgeS001G005082P04LogK : Rat) * L2.lo)) = N3.frac (287748069738000312339777686153313082359507940150680128006576571415940067983934687473590962365496768123736367938368871991197397853841395890270871252755042267) (285503530807308197304962325897569209464250816467348583493740671871863519410354557275747390014840463366670990674046794436977669476057088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1129829702619628766851608815497515981280995721369174040163717287179081388841251449927401371419673327839991222141037987451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2657778323151669036729831106537371549921753055114226813614458618152620398874573333185139339774514858977009949547490159122410304940749619200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (9745187184889453134676047390637029016379761202085498316586348266559608129206768888345510912506554482915703148340797250115504451449415270400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-427564476706089107406879308665073094854657381104703899625811464175568573006462916468492903806323395816813169196281664596304568 : Int) * 2657778323151669036729831106537371549921753055114226813614458618152620398874573333185139339774514858977009949547490159122410304940749619200000000000 + (1882116251057428071977707869047553574269148191397691893535440865341296543249593056471252792595230148080157599658411739659236087554079860679 : Int) * 1129829702619628766851608815497515981280995721369174040163717287179081388841251449927401371419673327839991222141037987451171875) * (9745187184889453134676047390637029016379761202085498316586348266559608129206768888345510912506554482915703148340797250115504451449415270400000000000 : Int) = (-3687897248277473308939190087735419071427960033443056542822267305809191493608699070107169686372352244589731848381881037062360098114478350980664269009 : Int) * 1129829702619628766851608815497515981280995721369174040163717287179081388841251449927401371419673327839991222141037987451171875 * 2657778323151669036729831106537371549921753055114226813614458618152620398874573333185139339774514858977009949547490159122410304940749619200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P04LogY) * q11EdgeS001G005082P04LogP6) / ((1 : Rat) - (q11EdgeS001G005082P04LogY ^ 2))))) = N3.frac (-3687897248277473308939190087735419071427960033443056542822267305809191493608699070107169686372352244589731848381881037062360098114478350980664269009) (9745187184889453134676047390637029016379761202085498316586348266559608129206768888345510912506554482915703148340797250115504451449415270400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (9745187184889453134676047390637029016379761202085498316586348266559608129206768888345510912506554482915703148340797250115504451449415270400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753092988104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (9745187184889453134676047390637029016379761202085498316586348266559608129206768888345510912506554482915703148340797250115504451449415270400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3687897248277473308939190087735419071427960033443056542822267305809191493608699070107169686372352244589731848381881037062360098114478350980664269009 : Int) * 753092988104 + (1 : Int) * 9745187184889453134676047390637029016379761202085498316586348266559608129206768888345510912506554482915703148340797250115504451449415270400000000000) * (9745187184889453134676047390637029016379761202085498316586348266559608129206768888345510912506554482915703148340797250115504451449415270400000000000 : Int) = (-3687897248264533091278388191518649821434501022486151943330009890222430543650768417679448528203950190017697058957677707408965886766221173380664269009 : Int) * 9745187184889453134676047390637029016379761202085498316586348266559608129206768888345510912506554482915703148340797250115504451449415270400000000000 * 753092988104 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P04LogY) * q11EdgeS001G005082P04LogP6) / ((1 : Rat) - (q11EdgeS001G005082P04LogY ^ 2))))) + ((q11EdgeS001G005082P04LogUp - q11EdgeS001G005082P04LogDown) / q11EdgeS001G005082P04LogDown)) = N3.frac (-3687897248264533091278388191518649821434501022486151943330009890222430543650768417679448528203950190017697058957677707408965886766221173380664269009) (9745187184889453134676047390637029016379761202085498316586348266559608129206768888345510912506554482915703148340797250115504451449415270400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G005082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9745187184889453134676047390637029016379761202085498316586348266559608129206768888345510912506554482915703148340797250115504451449415270400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (95167843602436065768320775299189736488083605489116194497913557290621173136784852425249130004946821122223663558015598145659223158685696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3687897248264533091278388191518649821434501022486151943330009890222430543650768417679448528203950190017697058957677707408965886766221173380664269009 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 9745187184889453134676047390637029016379761202085498316586348266559608129206768888345510912506554482915703148340797250115504451449415270400000000000) * (95167843602436065768320775299189736488083605489116194497913557290621173136784852425249130004946821122223663558015598145659223158685696000000000000000000000 : Int) = (95916023380913444530916437035704678455235107495330212536450889924299341923296699204652613645426032779986473855469039714327306854398988221530557219820354231 : Int) * 9745187184889453134676047390637029016379761202085498316586348266559608129206768888345510912506554482915703148340797250115504451449415270400000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P04LogY) * q11EdgeS001G005082P04LogP6) / ((1 : Rat) - (q11EdgeS001G005082P04LogY ^ 2))))) + ((q11EdgeS001G005082P04LogUp - q11EdgeS001G005082P04LogDown) / q11EdgeS001G005082P04LogDown)) + ((q11EdgeS001G005082P04LogK : Rat) * L2.hi)) = N3.frac (95916023380913444530916437035704678455235107495330212536450889924299341923296699204652613645426032779986473855469039714327306854398988221530557219820354231) (95167843602436065768320775299189736488083605489116194497913557290621173136784852425249130004946821122223663558015598145659223158685696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (285503530807308197304962325897569209464250816467348583493740671871863519410354557275747390014840463366670990674046794436977669476057088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1108155642252 : Int) * 285503530807308197304962325897569209464250816467348583493740671871863519410354557275747390014840463366670990674046794436977669476057088000000000000000000000 ≤ (287748069738000312339777686153313082359507940150680128006576571415940067983934687473590962365496768123736367938368871991197397853841395890270871252755042267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44405824120521134707583400981745749081046928938411810626467902005608084416867597281441485186033453430587812159615201590423440586880156674420847580851208192 rfl
  have hInt115 : (287748069738000312339777686153313082359507940150680128006576571415940067983934687473590962365496768123736367938368871991197397853841395890270871252755042267 : Int) * 1099511627776 < ((1108155642252 : Int)+1) * 285503530807308197304962325897569209464250816467348583493740671871863519410354557275747390014840463366670990674046794436977669476057088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 241097706686787062597378924915823460383203887528936772867272769866255434993486959994305904828807009936083178514431592846554228889176931325579152419148791807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082P04LogY) * q11EdgeS001G005082P04LogP6) / ((1 : Rat) - (q11EdgeS001G005082P04LogY ^ 2))))) + ((q11EdgeS001G005082P04LogK : Rat) * L2.lo))) = N3.frac (1108155642252) 1099511627776 := root129_rdn_cert (1108155642252 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (95167843602436065768320775299189736488083605489116194497913557290621173136784852425249130004946821122223663558015598145659223158685696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1108155643811 : Int)-1) * 95167843602436065768320775299189736488083605489116194497913557290621173136784852425249130004946821122223663558015598145659223158685696000000000000000000000 < (95916023380913444530916437035704678455235107495330212536450889924299341923296699204652613645426032779986473855469039714327306854398988221530557219820354231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82088140094005387889915430237693957075253842852581933434541462158256945957650221620973553418191755139619967146368592048664521304572498888986730823738720255 rfl
  have hInt119 : (95916023380913444530916437035704678455235107495330212536450889924299341923296699204652613645426032779986473855469039714327306854398988221530557219820354231 : Int) * 1099511627776 ≤ (1108155643811 : Int) * 95167843602436065768320775299189736488083605489116194497913557290621173136784852425249130004946821122223663558015598145659223158685696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13079703508430677878405345061495779412829762636534261063372095132364227179134630804275576586755065982603696411647006096994701854113197111013269176261279744 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P04LogY) * q11EdgeS001G005082P04LogP6) / ((1 : Rat) - (q11EdgeS001G005082P04LogY ^ 2))))) + ((q11EdgeS001G005082P04LogUp - q11EdgeS001G005082P04LogDown) / q11EdgeS001G005082P04LogDown)) + ((q11EdgeS001G005082P04LogK : Rat) * L2.hi))) = N3.frac (1108155643811) 1099511627776 := root129_rup_cert (1108155643811 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G005082P04LogPositive.lo = N3.frac (277038910563) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G005082P04LogPositive.hi = N3.frac (1108155643811) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1108155642252 : Int) * 274877906944 = (277038910563 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082P04LogY) * q11EdgeS001G005082P04LogP6) / ((1 : Rat) - (q11EdgeS001G005082P04LogY ^ 2))))) + ((q11EdgeS001G005082P04LogK : Rat) * L2.lo))) = q11EdgeS001G005082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1108155643811 : Int) * 1099511627776 = (1108155643811 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G005082P04LogY * q11EdgeS001G005082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P04LogY) * q11EdgeS001G005082P04LogP6) / ((1 : Rat) - (q11EdgeS001G005082P04LogY ^ 2))))) + ((q11EdgeS001G005082P04LogUp - q11EdgeS001G005082P04LogDown) / q11EdgeS001G005082P04LogDown)) + ((q11EdgeS001G005082P04LogK : Rat) * L2.hi))) = q11EdgeS001G005082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G005082P04LogValue : QI := ⟨((277038910563 : Rat) / 274877906944), ((1108155643811 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G005082P04LogValue_exact : logI q11EdgeS001G005082P04LogArgument = q11EdgeS001G005082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G005082P04LogArgument q11EdgeS001G005082P04LogK q11EdgeS001G005082P04LogPositive q11EdgeS001G005082P04LogValue q11EdgeS001G005082P04LogK_exact q11EdgeS001G005082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P04LogArgument = N3.frac (68660478357379124278063633699432566213599561) (25060980355371287241296828628707514025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25060980355371287241296828628707514025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25060980355371287241296828628707514024999999 rfl
  have hInt7 : (0 : Int) * 25060980355371287241296828628707514025000000 < (68660478357379124278063633699432566213599561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68660478357379124278063633699432566213599560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G005082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082P04LogPositive.lo = N3.frac (277038910563) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G005082P04LogPositive.hi = N3.frac (1108155643811) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G005082P04LogValue.lo = N3.frac (277038910563) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G005082P04LogValue.hi = N3.frac (1108155643811) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (277038910563 : Int) * 274877906944 = (277038910563 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G005082P04LogPositive.lo = q11EdgeS001G005082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1108155643811 : Int) * 1099511627776 = (1108155643811 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G005082P04LogPositive.hi = q11EdgeS001G005082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G005082P04AtanMagnitude : Rat := ((8276513891820158895331 : Rat) / 399745113650000000000)
def q11EdgeS001G005082P04AtanReduced : Rat := ((399745113650000000000 : Rat) / 8276513891820158895331)
def q11EdgeS001G005082P04AtanRatio : Rat := ((399745113650000000000 : Rat) / 8276513891820158895331)
def q11EdgeS001G005082P04AtanDown : Rat := ((6638126969 : Rat) / 137438953472)
def q11EdgeS001G005082P04AtanUp : Rat := ((53105015753 : Rat) / 1099511627776)
def q11EdgeS001G005082P04AtanIndex : Nat := 0
theorem q11EdgeS001G005082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G005082P04AtanArgument = q11EdgeS001G005082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G005082P04AtanArgument = N3.frac (8276513891820158895331) (399745113650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt5 : (0 : Int) * 399745113650000000000 ≤ (8276513891820158895331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8276513891820158895331 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G005082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G005082P04AtanMagnitude = N3.frac (8276513891820158895331) (399745113650000000000) := rfl
  have hInt8 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8276513891820158895331 : Int) * 399745113650000000000 = (8276513891820158895331 : Int) * 399745113650000000000 := rfl
  have hBridge11 : q11EdgeS001G005082P04AtanArgument = q11EdgeS001G005082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G005082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G005082P04AtanMagnitude = q11EdgeS001G005082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G005082P04AtanMagnitude = N3.frac (8276513891820158895331) (399745113650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt5 : (1 : Int) * 399745113650000000000 < (8276513891820158895331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7876768778170158895330 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G005082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8276513891820158895331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8276513891820158895331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 399745113650000000000 * (8276513891820158895331 : Int) = (399745113650000000000 : Int) * 1 * (8276513891820158895331 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G005082P04AtanMagnitude) = N3.frac (399745113650000000000) (8276513891820158895331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G005082P04AtanReduced = N3.frac (399745113650000000000) (8276513891820158895331) := rfl
  have hInt14 : (8276513891820158895331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8276513891820158895331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (399745113650000000000 : Int) * 8276513891820158895331 = (399745113650000000000 : Int) * 8276513891820158895331 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G005082P04AtanMagnitude) = q11EdgeS001G005082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G005082P04AtanIndex_exact : atIdx q11EdgeS001G005082P04AtanReduced = q11EdgeS001G005082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G005082P04AtanReduced = N3.frac (399745113650000000000) (8276513891820158895331) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8276513891820158895331 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8276513891820158895330 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (399745113650000000000 : Int) * 8 < (1 : Int) * 8276513891820158895331 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5078552982620158895330 rfl
  have hBridge13 : q11EdgeS001G005082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G005082P04AtanIndex]
theorem q11EdgeS001G005082P04AtanRatio_exact : (q11EdgeS001G005082P04AtanReduced - (q11EdgeS001G005082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G005082P04AtanReduced * ((q11EdgeS001G005082P04AtanIndex : Rat) / 4)) = q11EdgeS001G005082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G005082P04AtanReduced = N3.frac (399745113650000000000) (8276513891820158895331) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G005082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G005082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G005082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G005082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8276513891820158895331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8276513891820158895331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((399745113650000000000 : Int) * 1 - (0 : Int) * 8276513891820158895331) * (8276513891820158895331 : Int) = (399745113650000000000 : Int) * 8276513891820158895331 * 1 := rfl
  have hBridge16 : (q11EdgeS001G005082P04AtanReduced - ((q11EdgeS001G005082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (399745113650000000000) (8276513891820158895331) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8276513891820158895331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399745113650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8276513891820158895331 * 1 := rfl
  have hBridge22 : (q11EdgeS001G005082P04AtanReduced * ((q11EdgeS001G005082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G005082P04AtanReduced * ((q11EdgeS001G005082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8276513891820158895331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8276513891820158895331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (399745113650000000000 : Int) * 1 * (8276513891820158895331 : Int) = (399745113650000000000 : Int) * 8276513891820158895331 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082P04AtanReduced - ((q11EdgeS001G005082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082P04AtanReduced * ((q11EdgeS001G005082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (399745113650000000000) (8276513891820158895331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G005082P04AtanRatio = N3.frac (399745113650000000000) (8276513891820158895331) := rfl
  have hInt35 : (8276513891820158895331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8276513891820158895331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (399745113650000000000 : Int) * 8276513891820158895331 = (399745113650000000000 : Int) * 8276513891820158895331 := rfl
  have hBridge38 : ((q11EdgeS001G005082P04AtanReduced - ((q11EdgeS001G005082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082P04AtanReduced * ((q11EdgeS001G005082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G005082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G005082P04AtanDown_exact : rdn q11EdgeS001G005082P04AtanRatio = q11EdgeS001G005082P04AtanDown := by
  have hBridge1 : q11EdgeS001G005082P04AtanRatio = N3.frac (399745113650000000000) (8276513891820158895331) := rfl
  have hInt2 : 0 < (8276513891820158895331 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (53105015752 : Int) * 8276513891820158895331 ≤ (399745113650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8057254654704325746088 rfl
  have hInt4 : (399745113650000000000 : Int) * 1099511627776 < ((53105015752 : Int)+1) * 8276513891820158895331 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219259237115833149242 rfl
  have hBridge5 : (rdn q11EdgeS001G005082P04AtanRatio) = N3.frac (53105015752) 1099511627776 := root129_rdn_cert (53105015752 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082P04AtanDown = N3.frac (6638126969) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53105015752 : Int) * 137438953472 = (6638126969 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G005082P04AtanRatio) = q11EdgeS001G005082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G005082P04AtanUp_exact : rup q11EdgeS001G005082P04AtanRatio = q11EdgeS001G005082P04AtanUp := by
  have hBridge1 : q11EdgeS001G005082P04AtanRatio = N3.frac (399745113650000000000) (8276513891820158895331) := rfl
  have hInt2 : 0 < (8276513891820158895331 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((53105015753 : Int)-1) * 8276513891820158895331 < (399745113650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8057254654704325746087 rfl
  have hInt4 : (399745113650000000000 : Int) * 1099511627776 ≤ (53105015753 : Int) * 8276513891820158895331 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 219259237115833149243 rfl
  have hBridge5 : (rup q11EdgeS001G005082P04AtanRatio) = N3.frac (53105015753) 1099511627776 := root129_rup_cert (53105015753 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082P04AtanUp = N3.frac (53105015753) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53105015753 : Int) * 1099511627776 = (53105015753 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G005082P04AtanRatio) = q11EdgeS001G005082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G005082P04AtanH0 : Rat := ((8326534250804459649751433260404519819074578835081457284065071144636475414824063956042595108921539104626496488110197 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS001G005082P04AtanH1 : Rat := ((146843058853996912975230951032279589553757040658879069674201637383486388208181523114395964283 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS001G005082P04AtanH2 : Rat := ((4663042057678615852788496610329088471298618283369556200614390764649877 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G005082P04AtanH3 : Rat := ((35260411062456370980836727393832980624020177119 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G005082P04AtanH4 : Rat := ((207387542679355303259975 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G005082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082P04AtanP1 : Rat := ((44064729656565126961 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G005082P04AtanP2 : Rat := ((1941700399706170211851883079314049095521 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G005082P04AtanP3 : Rat := ((85560503187096839466431908269266960183584256000732581441681 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G005082P04AtanP4 : Rat := ((3770200442219101165728108176117808979616197976676433911859816012715558182261441 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G005082P04AtanP5 : Rat := ((166132863237446983505395675918893971419685688647450266621186826747137609407774253130954388259810801 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G005082P04AtanP6 : Rat := ((7320599705629208423921558711864473618571225819291712121168243852055399679996538121546237157381364224240695412404105761 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G005082P04AtanH6_exact : hsum (-q11EdgeS001G005082P04AtanDown ^ 2) 6 0 = q11EdgeS001G005082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G005082P04AtanDown = N3.frac (6638126969) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6638126969 : Int) * (6638126969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44064729656565126961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P04AtanDown ^ 2) = (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) := pow_two q11EdgeS001G005082P04AtanDown
  have hBridge8 : (q11EdgeS001G005082P04AtanDown ^ 2) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P04AtanDown ^ 2)) = N3.frac (-44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G005082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G005082P04AtanH5_exact : hsum (-q11EdgeS001G005082P04AtanDown ^ 2) 5 1 = q11EdgeS001G005082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G005082P04AtanDown = N3.frac (6638126969) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6638126969 : Int) * (6638126969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44064729656565126961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P04AtanDown ^ 2) = (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) := pow_two q11EdgeS001G005082P04AtanDown
  have hBridge8 : (q11EdgeS001G005082P04AtanDown ^ 2) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P04AtanDown ^ 2)) = N3.frac (-44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-44064729656565126961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P04AtanDown ^ 2)) * q11EdgeS001G005082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082P04AtanDown ^ 2)) * q11EdgeS001G005082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082P04AtanDown ^ 2)) * q11EdgeS001G005082P04AtanH6)) = q11EdgeS001G005082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P04AtanDown ^ 2) 5 0 q11EdgeS001G005082P04AtanH6 q11EdgeS001G005082P04AtanH5 q11EdgeS001G005082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6fc9cfe7b2f74c2f : q11EdgeS001G005082P04AtanH4 = N3.frac (207387542679355303259975) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G005082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P04AtanH4_exact : hsum (-q11EdgeS001G005082P04AtanDown ^ 2) 4 2 = q11EdgeS001G005082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G005082P04AtanDown = N3.frac (6638126969) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6638126969 : Int) * (6638126969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44064729656565126961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P04AtanDown ^ 2) = (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) := pow_two q11EdgeS001G005082P04AtanDown
  have hBridge8 : (q11EdgeS001G005082P04AtanDown ^ 2) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P04AtanDown ^ 2)) = N3.frac (-44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P04AtanH4 = N3.frac (207387542679355303259975) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6fc9cfe7b2f74c2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-44064729656565126961 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-44064729656565126961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P04AtanDown ^ 2)) * q11EdgeS001G005082P04AtanH5) = N3.frac (-44064729656565126961) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-44064729656565126961 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207387542679355303259975 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082P04AtanDown ^ 2)) * q11EdgeS001G005082P04AtanH5)) = N3.frac (207387542679355303259975) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207387542679355303259975 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207387542679355303259975 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082P04AtanDown ^ 2)) * q11EdgeS001G005082P04AtanH5)) = q11EdgeS001G005082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P04AtanDown ^ 2) 4 1 q11EdgeS001G005082P04AtanH5 q11EdgeS001G005082P04AtanH4 q11EdgeS001G005082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5990995239e5b8e1 : q11EdgeS001G005082P04AtanH3 = N3.frac (35260411062456370980836727393832980624020177119) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G005082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P04AtanH3_exact : hsum (-q11EdgeS001G005082P04AtanDown ^ 2) 3 3 = q11EdgeS001G005082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G005082P04AtanDown = N3.frac (6638126969) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6638126969 : Int) * (6638126969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44064729656565126961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P04AtanDown ^ 2) = (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) := pow_two q11EdgeS001G005082P04AtanDown
  have hBridge8 : (q11EdgeS001G005082P04AtanDown ^ 2) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P04AtanDown ^ 2)) = N3.frac (-44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P04AtanH3 = N3.frac (35260411062456370980836727393832980624020177119) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5990995239e5b8e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P04AtanH4 = N3.frac (207387542679355303259975) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6fc9cfe7b2f74c2f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-44064729656565126961 : Int) * (207387542679355303259975 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-9138476002305153622264335720289143064685975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P04AtanDown ^ 2)) * q11EdgeS001G005082P04AtanH4) = N3.frac (-9138476002305153622264335720289143064685975) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-9138476002305153622264335720289143064685975 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35260411062456370980836727393832980624020177119 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082P04AtanDown ^ 2)) * q11EdgeS001G005082P04AtanH4)) = N3.frac (35260411062456370980836727393832980624020177119) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35260411062456370980836727393832980624020177119 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35260411062456370980836727393832980624020177119 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082P04AtanDown ^ 2)) * q11EdgeS001G005082P04AtanH4)) = q11EdgeS001G005082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P04AtanDown ^ 2) 3 2 q11EdgeS001G005082P04AtanH4 q11EdgeS001G005082P04AtanH3 q11EdgeS001G005082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d8757dc642f5a2bb : q11EdgeS001G005082P04AtanH2 = N3.frac (4663042057678615852788496610329088471298618283369556200614390764649877) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G005082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P04AtanH2_exact : hsum (-q11EdgeS001G005082P04AtanDown ^ 2) 2 4 = q11EdgeS001G005082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G005082P04AtanDown = N3.frac (6638126969) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6638126969 : Int) * (6638126969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44064729656565126961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P04AtanDown ^ 2) = (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) := pow_two q11EdgeS001G005082P04AtanDown
  have hBridge8 : (q11EdgeS001G005082P04AtanDown ^ 2) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P04AtanDown ^ 2)) = N3.frac (-44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P04AtanH2 = N3.frac (4663042057678615852788496610329088471298618283369556200614390764649877) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d8757dc642f5a2bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P04AtanH3 = N3.frac (35260411062456370980836727393832980624020177119) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5990995239e5b8e1
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-44064729656565126961 : Int) * (35260411062456370980836727393832980624020177119 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-1553740481046498327512750699412508581803397567119596347361942205359 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P04AtanDown ^ 2)) * q11EdgeS001G005082P04AtanH3) = N3.frac (-1553740481046498327512750699412508581803397567119596347361942205359) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-1553740481046498327512750699412508581803397567119596347361942205359 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4663042057678615852788496610329088471298618283369556200614390764649877 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082P04AtanDown ^ 2)) * q11EdgeS001G005082P04AtanH3)) = N3.frac (4663042057678615852788496610329088471298618283369556200614390764649877) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4663042057678615852788496610329088471298618283369556200614390764649877 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4663042057678615852788496610329088471298618283369556200614390764649877 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082P04AtanDown ^ 2)) * q11EdgeS001G005082P04AtanH3)) = q11EdgeS001G005082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P04AtanDown ^ 2) 2 3 q11EdgeS001G005082P04AtanH3 q11EdgeS001G005082P04AtanH2 q11EdgeS001G005082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b595bd71c951926d : q11EdgeS001G005082P04AtanH1 = N3.frac (146843058853996912975230951032279589553757040658879069674201637383486388208181523114395964283) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G005082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P04AtanH1_exact : hsum (-q11EdgeS001G005082P04AtanDown ^ 2) 1 5 = q11EdgeS001G005082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G005082P04AtanDown = N3.frac (6638126969) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6638126969 : Int) * (6638126969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44064729656565126961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P04AtanDown ^ 2) = (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) := pow_two q11EdgeS001G005082P04AtanDown
  have hBridge8 : (q11EdgeS001G005082P04AtanDown ^ 2) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P04AtanDown ^ 2)) = N3.frac (-44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P04AtanH1 = N3.frac (146843058853996912975230951032279589553757040658879069674201637383486388208181523114395964283) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b595bd71c951926d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P04AtanH2 = N3.frac (4663042057678615852788496610329088471298618283369556200614390764649877) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d8757dc642f5a2bb
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-44064729656565126961 : Int) * (4663042057678615852788496610329088471298618283369556200614390764649877 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-205475687648801377272472099772396447145834008880703418594751304283011868484345363218033797 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P04AtanDown ^ 2)) * q11EdgeS001G005082P04AtanH2) = N3.frac (-205475687648801377272472099772396447145834008880703418594751304283011868484345363218033797) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-205475687648801377272472099772396447145834008880703418594751304283011868484345363218033797 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146843058853996912975230951032279589553757040658879069674201637383486388208181523114395964283 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082P04AtanDown ^ 2)) * q11EdgeS001G005082P04AtanH2)) = N3.frac (146843058853996912975230951032279589553757040658879069674201637383486388208181523114395964283) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146843058853996912975230951032279589553757040658879069674201637383486388208181523114395964283 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146843058853996912975230951032279589553757040658879069674201637383486388208181523114395964283 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082P04AtanDown ^ 2)) * q11EdgeS001G005082P04AtanH2)) = q11EdgeS001G005082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P04AtanDown ^ 2) 1 4 q11EdgeS001G005082P04AtanH2 q11EdgeS001G005082P04AtanH1 q11EdgeS001G005082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cf2fc3a6554ee6c8 : q11EdgeS001G005082P04AtanH0 = N3.frac (8326534250804459649751433260404519819074578835081457284065071144636475414824063956042595108921539104626496488110197) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G005082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P04AtanH0_exact : hsum (-q11EdgeS001G005082P04AtanDown ^ 2) 0 6 = q11EdgeS001G005082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G005082P04AtanDown = N3.frac (6638126969) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6638126969 : Int) * (6638126969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44064729656565126961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P04AtanDown ^ 2) = (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) := pow_two q11EdgeS001G005082P04AtanDown
  have hBridge8 : (q11EdgeS001G005082P04AtanDown ^ 2) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P04AtanDown ^ 2)) = N3.frac (-44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P04AtanH0 = N3.frac (8326534250804459649751433260404519819074578835081457284065071144636475414824063956042595108921539104626496488110197) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_cf2fc3a6554ee6c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P04AtanH1 = N3.frac (146843058853996912975230951032279589553757040658879069674201637383486388208181523114395964283) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b595bd71c951926d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-44064729656565126961 : Int) * (146843058853996912975230951032279589553757040658879069674201637383486388208181523114395964283 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-6470599690344456116906213899534247978722957653086948383710388915247359726585138717563129187361816723293916333963 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P04AtanDown ^ 2)) * q11EdgeS001G005082P04AtanH1) = N3.frac (-6470599690344456116906213899534247978722957653086948383710388915247359726585138717563129187361816723293916333963) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-6470599690344456116906213899534247978722957653086948383710388915247359726585138717563129187361816723293916333963 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8326534250804459649751433260404519819074578835081457284065071144636475414824063956042595108921539104626496488110197 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082P04AtanDown ^ 2)) * q11EdgeS001G005082P04AtanH1)) = N3.frac (8326534250804459649751433260404519819074578835081457284065071144636475414824063956042595108921539104626496488110197) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8326534250804459649751433260404519819074578835081457284065071144636475414824063956042595108921539104626496488110197 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8326534250804459649751433260404519819074578835081457284065071144636475414824063956042595108921539104626496488110197 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082P04AtanDown ^ 2)) * q11EdgeS001G005082P04AtanH1)) = q11EdgeS001G005082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P04AtanDown ^ 2) 0 5 q11EdgeS001G005082P04AtanH1 q11EdgeS001G005082P04AtanH0 q11EdgeS001G005082P04AtanH1_exact hBridge33
theorem q11EdgeS001G005082P04AtanP0_exact : (q11EdgeS001G005082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G005082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G005082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_792a7de183fe37d2 : q11EdgeS001G005082P04AtanP1 = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G005082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P04AtanP1_exact : (q11EdgeS001G005082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G005082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G005082P04AtanP1 = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_792a7de183fe37d2
  have hBridge2 : q11EdgeS001G005082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082P04AtanDown = N3.frac (6638126969) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6638126969 : Int) * (6638126969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44064729656565126961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P04AtanDown ^ 2) = (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) := pow_two q11EdgeS001G005082P04AtanDown
  have hBridge10 : (q11EdgeS001G005082P04AtanDown ^ 2) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (44064729656565126961 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44064729656565126961 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P04AtanP0 * (q11EdgeS001G005082P04AtanDown ^ 2)) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44064729656565126961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (44064729656565126961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P04AtanP0 * (q11EdgeS001G005082P04AtanDown ^ 2)) = q11EdgeS001G005082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P04AtanDown ^ 2) 0 q11EdgeS001G005082P04AtanP0 q11EdgeS001G005082P04AtanP1 q11EdgeS001G005082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_13071d51fc2d15cd : q11EdgeS001G005082P04AtanP2 = N3.frac (1941700399706170211851883079314049095521) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G005082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P04AtanP2_exact : (q11EdgeS001G005082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G005082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G005082P04AtanP2 = N3.frac (1941700399706170211851883079314049095521) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_13071d51fc2d15cd
  have hBridge2 : q11EdgeS001G005082P04AtanP1 = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_792a7de183fe37d2
  have hBridge3 : q11EdgeS001G005082P04AtanDown = N3.frac (6638126969) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6638126969 : Int) * (6638126969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44064729656565126961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P04AtanDown ^ 2) = (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) := pow_two q11EdgeS001G005082P04AtanDown
  have hBridge10 : (q11EdgeS001G005082P04AtanDown ^ 2) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44064729656565126961 : Int) * (44064729656565126961 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (1941700399706170211851883079314049095521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P04AtanP1 * (q11EdgeS001G005082P04AtanDown ^ 2)) = N3.frac (1941700399706170211851883079314049095521) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1941700399706170211851883079314049095521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (1941700399706170211851883079314049095521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P04AtanP1 * (q11EdgeS001G005082P04AtanDown ^ 2)) = q11EdgeS001G005082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P04AtanDown ^ 2) 1 q11EdgeS001G005082P04AtanP1 q11EdgeS001G005082P04AtanP2 q11EdgeS001G005082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cd69b8dc5b2e0a6d : q11EdgeS001G005082P04AtanP3 = N3.frac (85560503187096839466431908269266960183584256000732581441681) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G005082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P04AtanP3_exact : (q11EdgeS001G005082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G005082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G005082P04AtanP3 = N3.frac (85560503187096839466431908269266960183584256000732581441681) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_cd69b8dc5b2e0a6d
  have hBridge2 : q11EdgeS001G005082P04AtanP2 = N3.frac (1941700399706170211851883079314049095521) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_13071d51fc2d15cd
  have hBridge3 : q11EdgeS001G005082P04AtanDown = N3.frac (6638126969) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6638126969 : Int) * (6638126969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44064729656565126961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P04AtanDown ^ 2) = (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) := pow_two q11EdgeS001G005082P04AtanDown
  have hBridge10 : (q11EdgeS001G005082P04AtanDown ^ 2) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1941700399706170211851883079314049095521 : Int) * (44064729656565126961 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (85560503187096839466431908269266960183584256000732581441681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P04AtanP2 * (q11EdgeS001G005082P04AtanDown ^ 2)) = N3.frac (85560503187096839466431908269266960183584256000732581441681) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85560503187096839466431908269266960183584256000732581441681 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (85560503187096839466431908269266960183584256000732581441681 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P04AtanP2 * (q11EdgeS001G005082P04AtanDown ^ 2)) = q11EdgeS001G005082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P04AtanDown ^ 2) 2 q11EdgeS001G005082P04AtanP2 q11EdgeS001G005082P04AtanP3 q11EdgeS001G005082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4e1dabe8ae810285 : q11EdgeS001G005082P04AtanP4 = N3.frac (3770200442219101165728108176117808979616197976676433911859816012715558182261441) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G005082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P04AtanP4_exact : (q11EdgeS001G005082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G005082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G005082P04AtanP4 = N3.frac (3770200442219101165728108176117808979616197976676433911859816012715558182261441) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4e1dabe8ae810285
  have hBridge2 : q11EdgeS001G005082P04AtanP3 = N3.frac (85560503187096839466431908269266960183584256000732581441681) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_cd69b8dc5b2e0a6d
  have hBridge3 : q11EdgeS001G005082P04AtanDown = N3.frac (6638126969) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6638126969 : Int) * (6638126969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44064729656565126961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P04AtanDown ^ 2) = (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) := pow_two q11EdgeS001G005082P04AtanDown
  have hBridge10 : (q11EdgeS001G005082P04AtanDown ^ 2) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85560503187096839466431908269266960183584256000732581441681 : Int) * (44064729656565126961 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (3770200442219101165728108176117808979616197976676433911859816012715558182261441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P04AtanP3 * (q11EdgeS001G005082P04AtanDown ^ 2)) = N3.frac (3770200442219101165728108176117808979616197976676433911859816012715558182261441) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3770200442219101165728108176117808979616197976676433911859816012715558182261441 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (3770200442219101165728108176117808979616197976676433911859816012715558182261441 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P04AtanP3 * (q11EdgeS001G005082P04AtanDown ^ 2)) = q11EdgeS001G005082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P04AtanDown ^ 2) 3 q11EdgeS001G005082P04AtanP3 q11EdgeS001G005082P04AtanP4 q11EdgeS001G005082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ab215ce8959cfcc0 : q11EdgeS001G005082P04AtanP5 = N3.frac (166132863237446983505395675918893971419685688647450266621186826747137609407774253130954388259810801) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G005082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P04AtanP5_exact : (q11EdgeS001G005082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G005082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G005082P04AtanP5 = N3.frac (166132863237446983505395675918893971419685688647450266621186826747137609407774253130954388259810801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ab215ce8959cfcc0
  have hBridge2 : q11EdgeS001G005082P04AtanP4 = N3.frac (3770200442219101165728108176117808979616197976676433911859816012715558182261441) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4e1dabe8ae810285
  have hBridge3 : q11EdgeS001G005082P04AtanDown = N3.frac (6638126969) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6638126969 : Int) * (6638126969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44064729656565126961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P04AtanDown ^ 2) = (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) := pow_two q11EdgeS001G005082P04AtanDown
  have hBridge10 : (q11EdgeS001G005082P04AtanDown ^ 2) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3770200442219101165728108176117808979616197976676433911859816012715558182261441 : Int) * (44064729656565126961 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (166132863237446983505395675918893971419685688647450266621186826747137609407774253130954388259810801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P04AtanP4 * (q11EdgeS001G005082P04AtanDown ^ 2)) = N3.frac (166132863237446983505395675918893971419685688647450266621186826747137609407774253130954388259810801) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166132863237446983505395675918893971419685688647450266621186826747137609407774253130954388259810801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (166132863237446983505395675918893971419685688647450266621186826747137609407774253130954388259810801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P04AtanP4 * (q11EdgeS001G005082P04AtanDown ^ 2)) = q11EdgeS001G005082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P04AtanDown ^ 2) 4 q11EdgeS001G005082P04AtanP4 q11EdgeS001G005082P04AtanP5 q11EdgeS001G005082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ffdeb0974c8be6f3 : q11EdgeS001G005082P04AtanP6 = N3.frac (7320599705629208423921558711864473618571225819291712121168243852055399679996538121546237157381364224240695412404105761) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G005082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P04AtanP6_exact : (q11EdgeS001G005082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G005082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G005082P04AtanP6 = N3.frac (7320599705629208423921558711864473618571225819291712121168243852055399679996538121546237157381364224240695412404105761) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_ffdeb0974c8be6f3
  have hBridge2 : q11EdgeS001G005082P04AtanP5 = N3.frac (166132863237446983505395675918893971419685688647450266621186826747137609407774253130954388259810801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ab215ce8959cfcc0
  have hBridge3 : q11EdgeS001G005082P04AtanDown = N3.frac (6638126969) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6638126969 : Int) * (6638126969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (44064729656565126961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P04AtanDown ^ 2) = (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanDown) := pow_two q11EdgeS001G005082P04AtanDown
  have hBridge10 : (q11EdgeS001G005082P04AtanDown ^ 2) = N3.frac (44064729656565126961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (166132863237446983505395675918893971419685688647450266621186826747137609407774253130954388259810801 : Int) * (44064729656565126961 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (7320599705629208423921558711864473618571225819291712121168243852055399679996538121546237157381364224240695412404105761 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P04AtanP5 * (q11EdgeS001G005082P04AtanDown ^ 2)) = N3.frac (7320599705629208423921558711864473618571225819291712121168243852055399679996538121546237157381364224240695412404105761) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7320599705629208423921558711864473618571225819291712121168243852055399679996538121546237157381364224240695412404105761 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (7320599705629208423921558711864473618571225819291712121168243852055399679996538121546237157381364224240695412404105761 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P04AtanP5 * (q11EdgeS001G005082P04AtanDown ^ 2)) = q11EdgeS001G005082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P04AtanDown ^ 2) 5 q11EdgeS001G005082P04AtanP5 q11EdgeS001G005082P04AtanP6 q11EdgeS001G005082P04AtanP5_exact hBridge19
def q11EdgeS001G005082P04AtanSeries : QI := ⟨((13572906559926767730219455422814209895509977522115521560829818066852940714072868596861835782257867381299324375653060465984449554504786034486584234271 : Rat) / (45045 * 2 ^ 481)), ((13572906560182552835232477317442032495354702269227458124694166331592202361918490573921874862297448238326799041014133230922046397890026089597042208481 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G005082P04AtanShifted : QI := ⟨((13572906559926767730219455422814209895509977522115521560829818066852940714072868596861835782257867381299324375653060465984449554504786034486584234271 : Rat) / (45045 * 2 ^ 481)), ((13572906560182552835232477317442032495354702269227458124694166331592202361918490573921874862297448238326799041014133230922046397890026089597042208481 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G005082P04AtanPositive : QI := ⟨((8167175756170035275821694857253421514046560405258443643600846123774985569977488737643059996087492217080248790602611300009034832064220789310943788382649032916919139 : Rat) / (859165191650390625 * 2 ^ 481)), ((8167175756174913989551919724675862258455560138597224396284272109075101115302770438340449365666634678487160002560276223168568158871412212124239391464442539694038173 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G005082P04AtanValue : QI := ⟨((1674045046607 : Rat) / 1099511627776), ((1674045046609 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f02e1e0ac8fd7841 : q11EdgeS001G005082P04AtanSeries.lo = N3.frac (13572906559926767730219455422814209895509977522115521560829818066852940714072868596861835782257867381299324375653060465984449554504786034486584234271) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G005082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fd087d31e3820e47 : q11EdgeS001G005082P04AtanSeries.hi = N3.frac (13572906560182552835232477317442032495354702269227458124694166331592202361918490573921874862297448238326799041014133230922046397890026089597042208481) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G005082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P04AtanSeries_exact : atser q11EdgeS001G005082P04AtanRatio = q11EdgeS001G005082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G005082P04AtanRatio q11EdgeS001G005082P04AtanDown q11EdgeS001G005082P04AtanUp q11EdgeS001G005082P04AtanH0 q11EdgeS001G005082P04AtanP6 q11EdgeS001G005082P04AtanSeries
    q11EdgeS001G005082P04AtanDown_exact q11EdgeS001G005082P04AtanUp_exact q11EdgeS001G005082P04AtanH0_exact q11EdgeS001G005082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P04AtanDown = N3.frac (6638126969) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G005082P04AtanUp = N3.frac (53105015753) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G005082P04AtanH0 = N3.frac (8326534250804459649751433260404519819074578835081457284065071144636475414824063956042595108921539104626496488110197) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_cf2fc3a6554ee6c8
  have hBridge7 : q11EdgeS001G005082P04AtanP6 = N3.frac (7320599705629208423921558711864473618571225819291712121168243852055399679996538121546237157381364224240695412404105761) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_ffdeb0974c8be6f3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (6638126969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6638126969 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G005082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6638126969 : Int) * (8326534250804459649751433260404519819074578835081457284065071144636475414824063956042595108921539104626496488110197 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (55272591568567293546487283272294842860493962387470824909173842716115087152249081336787181105279561235409259009708086549602893 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanH0) = N3.frac (55272591568567293546487283272294842860493962387470824909173842716115087152249081336787181105279561235409259009708086549602893) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6638126969 : Int) * (7320599705629208423921558711864473618571225819291712121168243852055399679996538121546237157381364224240695412404105761 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (48595070335190709552955683625744462600426673358429434709711115300697394697858989531272676854883131274943923764394271578422368409 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanP6) = N3.frac (48595070335190709552955683625744462600426673358429434709711115300697394697858989531272676854883131274943923764394271578422368409) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (48595070335190709552955683625744462600426673358429434709711115300697394697858989531272676854883131274943923764394271578422368409 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (48595070335190709552955683625744462600426673358429434709711115300697394697858989531272676854883131274943923764394271578422368409 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanP6) / (13 : Rat)) = N3.frac (48595070335190709552955683625744462600426673358429434709711115300697394697858989531272676854883131274943923764394271578422368409) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((55272591568567293546487283272294842860493962387470824909173842716115087152249081336787181105279561235409259009708086549602893 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (48595070335190709552955683625744462600426673358429434709711115300697394697858989531272676854883131274943923764394271578422368409 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (13572906559926767730219455422814209895509977522115521560829818066852940714072868596861835782257867381299324375653060465984449554504786034486584234271 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanH0) - ((q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanP6) / (13 : Rat))) = N3.frac (13572906559926767730219455422814209895509977522115521560829818066852940714072868596861835782257867381299324375653060465984449554504786034486584234271) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((55272591568567293546487283272294842860493962387470824909173842716115087152249081336787181105279561235409259009708086549602893 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (48595070335190709552955683625744462600426673358429434709711115300697394697858989531272676854883131274943923764394271578422368409 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (13572906559926768066983292845685827097492865048524647381786664440768923252370897630694781038420664833018974979993160201345841241757088072953597308641 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanH0) + ((q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanP6) / (13 : Rat))) = N3.frac (13572906559926768066983292845685827097492865048524647381786664440768923252370897630694781038420664833018974979993160201345841241757088072953597308641) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((53105015753 : Int) * 137438953472 - (6638126969 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G005082P04AtanUp - q11EdgeS001G005082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13572906559926768066983292845685827097492865048524647381786664440768923252370897630694781038420664833018974979993160201345841241757088072953597308641 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (13572906560182552835232477317442032495354702269227458124694166331592202361918490573921874862297448238326799041014133230922046397890026089597042208481 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanH0) + ((q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G005082P04AtanUp - q11EdgeS001G005082P04AtanDown)) = N3.frac (13572906560182552835232477317442032495354702269227458124694166331592202361918490573921874862297448238326799041014133230922046397890026089597042208481) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G005082P04AtanSeries.lo = N3.frac (13572906559926767730219455422814209895509977522115521560829818066852940714072868596861835782257867381299324375653060465984449554504786034486584234271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f02e1e0ac8fd7841
  have hBridge52 : q11EdgeS001G005082P04AtanSeries.hi = N3.frac (13572906560182552835232477317442032495354702269227458124694166331592202361918490573921874862297448238326799041014133230922046397890026089597042208481) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fd087d31e3820e47
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13572906559926767730219455422814209895509977522115521560829818066852940714072868596861835782257867381299324375653060465984449554504786034486584234271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (13572906559926767730219455422814209895509977522115521560829818066852940714072868596861835782257867381299324375653060465984449554504786034486584234271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanH0) - ((q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanP6) / (13 : Rat))) = q11EdgeS001G005082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13572906560182552835232477317442032495354702269227458124694166331592202361918490573921874862297448238326799041014133230922046397890026089597042208481 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (13572906560182552835232477317442032495354702269227458124694166331592202361918490573921874862297448238326799041014133230922046397890026089597042208481 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanH0) + ((q11EdgeS001G005082P04AtanDown * q11EdgeS001G005082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G005082P04AtanUp - q11EdgeS001G005082P04AtanDown)) = q11EdgeS001G005082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b40e51d50c7f44c5 : q11EdgeS001G005082P04AtanShifted.lo = N3.frac (13572906559926767730219455422814209895509977522115521560829818066852940714072868596861835782257867381299324375653060465984449554504786034486584234271) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G005082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73e098853761c514 : q11EdgeS001G005082P04AtanShifted.hi = N3.frac (13572906560182552835232477317442032495354702269227458124694166331592202361918490573921874862297448238326799041014133230922046397890026089597042208481) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G005082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P04AtanShifted_exact : atanS q11EdgeS001G005082P04AtanReduced = q11EdgeS001G005082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G005082P04AtanReduced q11EdgeS001G005082P04AtanRatio q11EdgeS001G005082P04AtanIndex q11EdgeS001G005082P04AtanSeries q11EdgeS001G005082P04AtanShifted
    q11EdgeS001G005082P04AtanIndex_exact q11EdgeS001G005082P04AtanRatio_exact q11EdgeS001G005082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P04AtanSeries.lo = N3.frac (13572906559926767730219455422814209895509977522115521560829818066852940714072868596861835782257867381299324375653060465984449554504786034486584234271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f02e1e0ac8fd7841
  have hBridge5 : q11EdgeS001G005082P04AtanSeries.hi = N3.frac (13572906560182552835232477317442032495354702269227458124694166331592202361918490573921874862297448238326799041014133230922046397890026089597042208481) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fd087d31e3820e47
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (13572906559926767730219455422814209895509977522115521560829818066852940714072868596861835782257867381299324375653060465984449554504786034486584234271 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (13572906559926767730219455422814209895509977522115521560829818066852940714072868596861835782257867381299324375653060465984449554504786034486584234271 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G005082P04AtanSeries.lo) = N3.frac (13572906559926767730219455422814209895509977522115521560829818066852940714072868596861835782257867381299324375653060465984449554504786034486584234271) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (13572906560182552835232477317442032495354702269227458124694166331592202361918490573921874862297448238326799041014133230922046397890026089597042208481 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (13572906560182552835232477317442032495354702269227458124694166331592202361918490573921874862297448238326799041014133230922046397890026089597042208481 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G005082P04AtanSeries.hi) = N3.frac (13572906560182552835232477317442032495354702269227458124694166331592202361918490573921874862297448238326799041014133230922046397890026089597042208481) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G005082P04AtanShifted.lo = N3.frac (13572906559926767730219455422814209895509977522115521560829818066852940714072868596861835782257867381299324375653060465984449554504786034486584234271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b40e51d50c7f44c5
  have hBridge17 : q11EdgeS001G005082P04AtanShifted.hi = N3.frac (13572906560182552835232477317442032495354702269227458124694166331592202361918490573921874862297448238326799041014133230922046397890026089597042208481) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_73e098853761c514
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (13572906559926767730219455422814209895509977522115521560829818066852940714072868596861835782257867381299324375653060465984449554504786034486584234271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (13572906559926767730219455422814209895509977522115521560829818066852940714072868596861835782257867381299324375653060465984449554504786034486584234271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G005082P04AtanSeries.lo) = q11EdgeS001G005082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (13572906560182552835232477317442032495354702269227458124694166331592202361918490573921874862297448238326799041014133230922046397890026089597042208481 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (13572906560182552835232477317442032495354702269227458124694166331592202361918490573921874862297448238326799041014133230922046397890026089597042208481 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G005082P04AtanSeries.hi) = q11EdgeS001G005082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G005082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_98a1909f94d7a73c : q11EdgeS001G005082P04AtanPositive.lo = N3.frac (8167175756170035275821694857253421514046560405258443643600846123774985569977488737643059996087492217080248790602611300009034832064220789310943788382649032916919139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G005082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c8f963f80de062e : q11EdgeS001G005082P04AtanPositive.hi = N3.frac (8167175756174913989551919724675862258455560138597224396284272109075101115302770438340449365666634678487160002560276223168568158871412212124239391464442539694038173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G005082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P04AtanPositive_exact : atanP q11EdgeS001G005082P04AtanMagnitude = q11EdgeS001G005082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G005082P04AtanMagnitude q11EdgeS001G005082P04AtanReduced q11EdgeS001G005082P04AtanShifted q11EdgeS001G005082P04AtanPositive
    q11EdgeS001G005082P04AtanReduced_exact q11EdgeS001G005082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P04AtanMagnitude = N3.frac (8276513891820158895331) (399745113650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt7 : (1 : Int) * 399745113650000000000 < (8276513891820158895331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7876768778170158895330 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G005082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G005082P04AtanShifted.lo = N3.frac (13572906559926767730219455422814209895509977522115521560829818066852940714072868596861835782257867381299324375653060465984449554504786034486584234271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b40e51d50c7f44c5
  have hBridge24 : q11EdgeS001G005082P04AtanShifted.hi = N3.frac (13572906560182552835232477317442032495354702269227458124694166331592202361918490573921874862297448238326799041014133230922046397890026089597042208481) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_73e098853761c514
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (13572906560182552835232477317442032495354702269227458124694166331592202361918490573921874862297448238326799041014133230922046397890026089597042208481 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8167175756170035275821694857253421514046560405258443643600846123774985569977488737643059996087492217080248790602611300009034832064220789310943788382649032916919139 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082P04AtanShifted.hi) = N3.frac (8167175756170035275821694857253421514046560405258443643600846123774985569977488737643059996087492217080248790602611300009034832064220789310943788382649032916919139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (13572906559926767730219455422814209895509977522115521560829818066852940714072868596861835782257867381299324375653060465984449554504786034486584234271 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8167175756174913989551919724675862258455560138597224396284272109075101115302770438340449365666634678487160002560276223168568158871412212124239391464442539694038173 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082P04AtanShifted.lo) = N3.frac (8167175756174913989551919724675862258455560138597224396284272109075101115302770438340449365666634678487160002560276223168568158871412212124239391464442539694038173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G005082P04AtanPositive.lo = N3.frac (8167175756170035275821694857253421514046560405258443643600846123774985569977488737643059996087492217080248790602611300009034832064220789310943788382649032916919139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_98a1909f94d7a73c
  have hBridge46 : q11EdgeS001G005082P04AtanPositive.hi = N3.frac (8167175756174913989551919724675862258455560138597224396284272109075101115302770438340449365666634678487160002560276223168568158871412212124239391464442539694038173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0c8f963f80de062e
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8167175756170035275821694857253421514046560405258443643600846123774985569977488737643059996087492217080248790602611300009034832064220789310943788382649032916919139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8167175756170035275821694857253421514046560405258443643600846123774985569977488737643059996087492217080248790602611300009034832064220789310943788382649032916919139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082P04AtanShifted.hi) = q11EdgeS001G005082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8167175756174913989551919724675862258455560138597224396284272109075101115302770438340449365666634678487160002560276223168568158871412212124239391464442539694038173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8167175756174913989551919724675862258455560138597224396284272109075101115302770438340449365666634678487160002560276223168568158871412212124239391464442539694038173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082P04AtanShifted.lo) = q11EdgeS001G005082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G005082P04AtanValue_exact : atanI q11EdgeS001G005082P04AtanArgument = q11EdgeS001G005082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G005082P04AtanArgument q11EdgeS001G005082P04AtanMagnitude q11EdgeS001G005082P04AtanPositive q11EdgeS001G005082P04AtanValue
    q11EdgeS001G005082P04AtanMagnitude_exact q11EdgeS001G005082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P04AtanArgument = N3.frac (8276513891820158895331) (399745113650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt7 : (0 : Int) * 399745113650000000000 ≤ (8276513891820158895331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8276513891820158895331 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G005082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082P04AtanPositive.lo = N3.frac (8167175756170035275821694857253421514046560405258443643600846123774985569977488737643059996087492217080248790602611300009034832064220789310943788382649032916919139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_98a1909f94d7a73c
  have hBridge10 : q11EdgeS001G005082P04AtanPositive.hi = N3.frac (8167175756174913989551919724675862258455560138597224396284272109075101115302770438340449365666634678487160002560276223168568158871412212124239391464442539694038173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0c8f963f80de062e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1674045046607 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8167175756170035275821694857253421514046560405258443643600846123774985569977488737643059996087492217080248790602611300009034832064220789310943788382649032916919139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 436892506897722677844615575584653049323167959967621940600396777440960077758228261060697910068180237320711446845224514711922722710232225047738937393967892858404864 rfl
  have hInt13 : (8167175756170035275821694857253421514046560405258443643600846123774985569977488737643059996087492217080248790602611300009034832064220789310943788382649032916919139 : Int) * 1099511627776 < ((1674045046607 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4927302876135414455280081049782823461390241591131912112837817534018576282987634408247742810012958214861844862372753441233109552088105360844817862606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G005082P04AtanPositive.lo) = N3.frac (1674045046607) 1099511627776 := root129_rdn_cert (1674045046607 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1674045046609 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8167175756174913989551919724675862258455560138597224396284272109075101115302770438340449365666634678487160002560276223168568158871412212124239391464442539694038173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 436899598837250454881535266261644445882519059000273000908873587463813856544585731393640989699247541015270400743695649062508648184004518681562843411404597911093247 rfl
  have hInt17 : (8167175756174913989551919724675862258455560138597224396284272109075101115302770438340449365666634678487160002560276223168568158871412212124239391464442539694038173 : Int) * 1099511627776 ≤ (1674045046609 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4927295784195886678243161359105832064830890492099261052529340723995722504201276937914799730381890911167285908474282306882523626614333067210993956588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G005082P04AtanPositive.hi) = N3.frac (1674045046609) 1099511627776 := root129_rup_cert (1674045046609 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G005082P04AtanValue.lo = N3.frac (1674045046607) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G005082P04AtanValue.hi = N3.frac (1674045046609) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1674045046607 : Int) * 1099511627776 = (1674045046607 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G005082P04AtanPositive.lo) = q11EdgeS001G005082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1674045046609 : Int) * 1099511627776 = (1674045046609 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G005082P04AtanPositive.hi) = q11EdgeS001G005082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G005082P04 : EV := ⟨⟨((-768083640357 : Rat) / 1099511627776), ((-768083639067 : Rat) / 1099511627776)⟩, ⟨((277038910563 : Rat) / 549755813888), ((1108155643811 : Rat) / 2199023255552)⟩, ⟨((1674045046607 : Rat) / 1099511627776), ((1674045046609 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G005082P04AtU_exact : edge q11EdgeS001G005082P04U q11EdgeS001G005082Y = q11EdgeS001G005082P04 := by
  refine q11Edge082_exact q11EdgeS001G005082P04U q11EdgeS001G005082Y q11EdgeS001G005082P04LogArgument q11EdgeS001G005082P04AtanArgument q11EdgeS001G005082P04LogValue q11EdgeS001G005082P04AtanValue q11EdgeS001G005082P04
    q11EdgeS001G005082P04LogArgument_exact q11EdgeS001G005082P04AtanArgument_exact q11EdgeS001G005082P04LogValue_exact q11EdgeS001G005082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P04U = N3.frac (8276513891820158895331) (5006094321461720845000) := rfl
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
  have hInt18 : (0 : Int) * 5006094321461720845000 ≤ (8276513891820158895331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8276513891820158895331 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G005082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001218864292344169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001218864292344168 rfl
  have hInt22 : (0 : Int) * 1001218864292344169 ≤ (79949022730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79949022730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G005082P04LogValue.lo = N3.frac (277038910563) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G005082P04LogValue.hi = N3.frac (1108155643811) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (277038910563 : Int) * (549755813888 : Int) = (277038910563 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P04LogValue.lo) = N3.frac (277038910563) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1108155643811 : Int) * (2199023255552 : Int) = (1108155643811 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P04LogValue.hi) = N3.frac (1108155643811) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G005082P04AtanValue.lo = N3.frac (1674045046607) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G005082P04AtanValue.hi = N3.frac (1674045046609) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((277038910563 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-272716903325 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P04LogValue.lo) - (1 : Rat)) = N3.frac (-272716903325) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110085178323811337959201203814400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8276513891820158895331 : Int) * (-272716903325 : Int) * (110085178323811337959201203814400 : Int) = (-90285809556141511269764924835023 : Int) * 5006094321461720845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P04LogValue.lo) - (1 : Rat))) = N3.frac (-90285809556141511269764924835023) (110085178323811337959201203814400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79949022730000000 : Int) * (1674045046607 : Int) * (8600404556547760778062594048 : Int) = (1045611449079898065446171875 : Int) * 1001218864292344169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G005082Y * q11EdgeS001G005082P04AtanValue.lo) = N3.frac (1045611449079898065446171875) (8600404556547760778062594048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110085178323811337959201203814400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110085178323811337959201203814400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-90285809556141511269764924835023 : Int) * 8600404556547760778062594048 + (1045611449079898065446171875 : Int) * 110085178323811337959201203814400) * (110085178323811337959201203814400 : Int) = (-76901983007918816032053924835023 : Int) * 110085178323811337959201203814400 * 8600404556547760778062594048 := rfl
  have hBridge57 : ((q11EdgeS001G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P04AtanValue.lo)) = N3.frac (-76901983007918816032053924835023) (110085178323811337959201203814400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1108155643811 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1090867611741 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1090867611741) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8276513891820158895331 : Int) * (-1090867611741 : Int) * (11008517832381133795920120381440000 : Int) = (-9028580942711065969628864765681271 : Int) * 5006094321461720845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9028580942711065969628864765681271) (11008517832381133795920120381440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79949022730000000 : Int) * (1674045046609 : Int) * (8600404556547760778062594048 : Int) = (1045611449081147268926328125 : Int) * 1001218864292344169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G005082Y * q11EdgeS001G005082P04AtanValue.hi) = N3.frac (1045611449081147268926328125) (8600404556547760778062594048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9028580942711065969628864765681271 : Int) * 8600404556547760778062594048 + (1045611449081147268926328125 : Int) * 11008517832381133795920120381440000) * (11008517832381133795920120381440000 : Int) = (-7690198287887197465403164765681271 : Int) * 11008517832381133795920120381440000 * 8600404556547760778062594048 := rfl
  have hBridge77 : ((q11EdgeS001G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P04AtanValue.hi)) = N3.frac (-7690198287887197465403164765681271) (11008517832381133795920120381440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110085178323811337959201203814400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-768083640357 : Int) * 110085178323811337959201203814400 ≤ (-76901983007918816032053924835023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63409681111783481615375193341952 rfl
  have hInt80 : (-76901983007918816032053924835023 : Int) * 1099511627776 < ((-768083640357 : Int)+1) * 110085178323811337959201203814400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46675497212027856343826010472447 rfl
  have hBridge81 : (rdn ((q11EdgeS001G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P04AtanValue.lo))) = N3.frac (-768083640357) 1099511627776 := root129_rdn_cert (-768083640357 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11008517832381133795920120381440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-768083639067 : Int)-1) * 11008517832381133795920120381440000 < (-7690198287887197465403164765681271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5211744461951378400927547291336703 rfl
  have hInt84 : (-7690198287887197465403164765681271 : Int) * 1099511627776 ≤ (-768083639067 : Int) * 11008517832381133795920120381440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5796773370429755394992573090103296 rfl
  have hBridge85 : (rup ((q11EdgeS001G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P04AtanValue.hi))) = N3.frac (-768083639067) 1099511627776 := root129_rup_cert (-768083639067 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G005082P04.g.lo = N3.frac (-768083640357) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-768083640357 : Int) * 1099511627776 = (-768083640357 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P04AtanValue.lo))) = q11EdgeS001G005082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G005082P04.g.hi = N3.frac (-768083639067) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-768083639067 : Int) * 1099511627776 = (-768083639067 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P04AtanValue.hi))) = q11EdgeS001G005082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G005082P04.l.lo = N3.frac (277038910563) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (277038910563 : Int) * 549755813888 = (277038910563 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P04LogValue.lo) = q11EdgeS001G005082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G005082P04.l.hi = N3.frac (1108155643811) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1108155643811 : Int) * 2199023255552 = (1108155643811 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P04LogValue.hi) = q11EdgeS001G005082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G005082P04.a.lo = N3.frac (1674045046607) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1674045046607 : Int) * 1099511627776 = (1674045046607 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G005082P04AtanValue.lo = q11EdgeS001G005082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G005082P04.a.hi = N3.frac (1674045046609) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1674045046609 : Int) * 1099511627776 = (1674045046609 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G005082P04AtanValue.hi = q11EdgeS001G005082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G005082P04_exact : edge (q11EdgeS001G005082X - pinnedEdge 4) q11EdgeS001G005082Y = q11EdgeS001G005082P04 := by
  rw [q11EdgeS001G005082P04U_exact]
  exact q11EdgeS001G005082P04AtU_exact

end Li2Lean.P0.Q11Data
end
