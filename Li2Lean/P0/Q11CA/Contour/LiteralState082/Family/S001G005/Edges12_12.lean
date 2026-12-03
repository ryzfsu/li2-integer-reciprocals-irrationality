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
def q11EdgeS001G005082F03U : Rat := ((29552414758032472486581 : Rat) / 5006094321461720845000)
def q11EdgeS001G005082F03LogArgument : Rat := ((873505014186662530763654157187180753225069561 : Rat) / 25060980355371287241296828628707514025000000)
def q11EdgeS001G005082F03AtanArgument : Rat := ((29552414758032472486581 : Rat) / 399745113650000000000)
theorem q11EdgeS001G005082F03U_exact : q11EdgeS001G005082X + frequencyEdge 3 = q11EdgeS001G005082F03U := by
  have hBridge1 : q11EdgeS001G005082X = N3.frac (12031084632916449529081) (5006094321461720845000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031084632916449529081 : Int) * 2 + (7 : Int) * 5006094321461720845000) * (5006094321461720845000 : Int) = (29552414758032472486581 : Int) * 5006094321461720845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G005082X + frequencyEdge 3) = N3.frac (29552414758032472486581) (5006094321461720845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G005082F03U = N3.frac (29552414758032472486581) (5006094321461720845000) := rfl
  have hInt9 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29552414758032472486581 : Int) * 5006094321461720845000 = (29552414758032472486581 : Int) * 5006094321461720845000 := rfl
  have hBridge12 : (q11EdgeS001G005082X + frequencyEdge 3) = q11EdgeS001G005082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G005082F03LogArgument_exact : q11EdgeS001G005082F03U ^ 2 + q11EdgeS001G005082Y ^ 2 = q11EdgeS001G005082F03LogArgument := by
  have hBridge1 : q11EdgeS001G005082F03U = N3.frac (29552414758032472486581) (5006094321461720845000) := rfl
  have hInt2 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29552414758032472486581 : Int) * (29552414758032472486581 : Int) * (25060980355371287241296828628707514025000000 : Int) = (873345218030775479347331657187180753225069561 : Int) * 5006094321461720845000 * 5006094321461720845000 := rfl
  have hBridge6 : (q11EdgeS001G005082F03U * q11EdgeS001G005082F03U) = N3.frac (873345218030775479347331657187180753225069561) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F03U ^ 2) = (q11EdgeS001G005082F03U * q11EdgeS001G005082F03U) := pow_two q11EdgeS001G005082F03U
  have hBridge8 : (q11EdgeS001G005082F03U ^ 2) = N3.frac (873345218030775479347331657187180753225069561) (25060980355371287241296828628707514025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((873345218030775479347331657187180753225069561 : Int) * 1002439214214851489651873145148300561 + (6391846235482056652900000000000000 : Int) * 25060980355371287241296828628707514025000000) * (25060980355371287241296828628707514025000000 : Int) = (873505014186662530763654157187180753225069561 : Int) * 25060980355371287241296828628707514025000000 * 1002439214214851489651873145148300561 := rfl
  have hBridge21 : ((q11EdgeS001G005082F03U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = N3.frac (873505014186662530763654157187180753225069561) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G005082F03LogArgument = N3.frac (873505014186662530763654157187180753225069561) (25060980355371287241296828628707514025000000) := rfl
  have hInt23 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (873505014186662530763654157187180753225069561 : Int) * 25060980355371287241296828628707514025000000 = (873505014186662530763654157187180753225069561 : Int) * 25060980355371287241296828628707514025000000 := rfl
  have hBridge26 : ((q11EdgeS001G005082F03U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = q11EdgeS001G005082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G005082F03AtanArgument_exact : q11EdgeS001G005082F03U / q11EdgeS001G005082Y = q11EdgeS001G005082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G005082F03U = N3.frac (29552414758032472486581) (5006094321461720845000) := rfl
  have hBridge2 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79949022730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29552414758032472486581 : Int) * 1001218864292344169 * (399745113650000000000 : Int) = (29552414758032472486581 : Int) * 5006094321461720845000 * (79949022730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G005082F03U / q11EdgeS001G005082Y) = N3.frac (29552414758032472486581) (399745113650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G005082F03AtanArgument = N3.frac (29552414758032472486581) (399745113650000000000) := rfl
  have hInt10 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29552414758032472486581 : Int) * 399745113650000000000 = (29552414758032472486581 : Int) * 399745113650000000000 := rfl
  have hBridge13 : (q11EdgeS001G005082F03U / q11EdgeS001G005082Y) = q11EdgeS001G005082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G005082F03LogK : Int := 5
def q11EdgeS001G005082F03LogDown : Rat := ((1197614910709 : Rat) / 1099511627776)
def q11EdgeS001G005082F03LogUp : Rat := ((598807455355 : Rat) / 549755813888)
def q11EdgeS001G005082F03LogY : Rat := ((98103282933 : Rat) / 2297126538485)
theorem q11EdgeS001G005082F03LogK_exact : logRed q11EdgeS001G005082F03LogArgument = q11EdgeS001G005082F03LogK := by
  have hBridge1 : q11EdgeS001G005082F03LogArgument = N3.frac (873505014186662530763654157187180753225069561) (25060980355371287241296828628707514025000000) := rfl
  have hInt2 : (25060980355371287241296828628707514025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11543399030504930595628546557305396127931959 : Int) * 873505014186662530763654157187180753225069561 + (402347266185155169567072470344199080020889474 : Int) * 25060980355371287241296828628707514025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G005082F03LogArgument.num = (873505014186662530763654157187180753225069561 : Int) ∧ q11EdgeS001G005082F03LogArgument.den = (25060980355371287241296828628707514025000000 : Nat) := N3.canonical hInt2 (-11543399030504930595628546557305396127931959) (402347266185155169567072470344199080020889474) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 873505014186662530763654157187180753225069561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (873505014186662530763654157187180753225069561 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 873505014186662530763654157187180753225069561 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (873505014186662530763654157187180753225069561 : Int) * 1 * (801951371371881191721498516118640448800000000 : Int) = (873505014186662530763654157187180753225069561 : Int) * 25060980355371287241296828628707514025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G005082F03LogArgument / pow2z (5 : Int)) = N3.frac (873505014186662530763654157187180753225069561) (801951371371881191721498516118640448800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (801951371371881191721498516118640448800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 801951371371881191721498516118640448799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (873505014186662530763654157187180753225069561 : Int) * 3 ≤ (4 : Int) * 801951371371881191721498516118640448800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 587290442927537174595031592913019535524791317 rfl
  have hBridge42 : (q11EdgeS001G005082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (801951371371881191721498516118640448800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 801951371371881191721498516118640448799999999 rfl
  have hInt45 : (2 : Int) * 801951371371881191721498516118640448800000000 ≤ (873505014186662530763654157187180753225069561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016612299816225208847965439324261362075208683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G005082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G005082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G005082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 873505014186662530763654157187180753225069561 : Int) - (Nat.log2 25060980355371287241296828628707514025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G005082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G005082F03LogDown_exact : rdn (q11EdgeS001G005082F03LogArgument / pow2z q11EdgeS001G005082F03LogK) = q11EdgeS001G005082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G005082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G005082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F03LogArgument = N3.frac (873505014186662530763654157187180753225069561) (25060980355371287241296828628707514025000000) := rfl
  have hInt10 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (801951371371881191721498516118640448800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (873505014186662530763654157187180753225069561 : Int) * 1 * (801951371371881191721498516118640448800000000 : Int) = (873505014186662530763654157187180753225069561 : Int) * 25060980355371287241296828628707514025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F03LogArgument / pow2z q11EdgeS001G005082F03LogK) = N3.frac (873505014186662530763654157187180753225069561) (801951371371881191721498516118640448800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (801951371371881191721498516118640448800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1197614910709 : Int) * 801951371371881191721498516118640448800000000 ≤ (873505014186662530763654157187180753225069561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 379699651834103329684901158746308506739726336 rfl
  have hInt18 : (873505014186662530763654157187180753225069561 : Int) * 1099511627776 < ((1197614910709 : Int)+1) * 801951371371881191721498516118640448800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 422251719537777862036597357372331942060273663 rfl
  have hBridge19 : (rdn (q11EdgeS001G005082F03LogArgument / pow2z q11EdgeS001G005082F03LogK)) = N3.frac (1197614910709) 1099511627776 := root129_rdn_cert (1197614910709 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082F03LogDown = N3.frac (1197614910709) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197614910709 : Int) * 1099511627776 = (1197614910709 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G005082F03LogArgument / pow2z q11EdgeS001G005082F03LogK)) = q11EdgeS001G005082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082F03LogUp_exact : rup (q11EdgeS001G005082F03LogArgument / pow2z q11EdgeS001G005082F03LogK) = q11EdgeS001G005082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G005082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G005082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F03LogArgument = N3.frac (873505014186662530763654157187180753225069561) (25060980355371287241296828628707514025000000) := rfl
  have hInt10 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (801951371371881191721498516118640448800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (873505014186662530763654157187180753225069561 : Int) * 1 * (801951371371881191721498516118640448800000000 : Int) = (873505014186662530763654157187180753225069561 : Int) * 25060980355371287241296828628707514025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F03LogArgument / pow2z q11EdgeS001G005082F03LogK) = N3.frac (873505014186662530763654157187180753225069561) (801951371371881191721498516118640448800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (801951371371881191721498516118640448800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1197614910710 : Int)-1) * 801951371371881191721498516118640448800000000 < (873505014186662530763654157187180753225069561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 379699651834103329684901158746308506739726335 rfl
  have hInt18 : (873505014186662530763654157187180753225069561 : Int) * 1099511627776 ≤ (1197614910710 : Int) * 801951371371881191721498516118640448800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 422251719537777862036597357372331942060273664 rfl
  have hBridge19 : (rup (q11EdgeS001G005082F03LogArgument / pow2z q11EdgeS001G005082F03LogK)) = N3.frac (1197614910710) 1099511627776 := root129_rup_cert (1197614910710 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082F03LogUp = N3.frac (598807455355) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197614910710 : Int) * 549755813888 = (598807455355 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G005082F03LogArgument / pow2z q11EdgeS001G005082F03LogK)) = q11EdgeS001G005082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082F03LogY_exact : logCoordinate q11EdgeS001G005082F03LogDown = q11EdgeS001G005082F03LogY := by
  have hBridge1 : q11EdgeS001G005082F03LogDown = N3.frac (1197614910709) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1197614910709 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (98103282933 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G005082F03LogDown - (1 : Rat)) = N3.frac (98103282933) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1197614910709 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2297126538485 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G005082F03LogDown + (1 : Rat)) = N3.frac (2297126538485) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98103282933 : Int) * 1099511627776 * (2297126538485 : Int) = (98103282933 : Int) * 1099511627776 * (2297126538485 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G005082F03LogDown - (1 : Rat)) / (q11EdgeS001G005082F03LogDown + (1 : Rat))) = N3.frac (98103282933) (2297126538485) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G005082F03LogDown = ((q11EdgeS001G005082F03LogDown - (1 : Rat)) / (q11EdgeS001G005082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G005082F03LogDown = N3.frac (98103282933) (2297126538485) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G005082F03LogY = N3.frac (98103282933) (2297126538485) := rfl
  have hInt23 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98103282933 : Int) * 2297126538485 = (98103282933 : Int) * 2297126538485 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G005082F03LogDown = q11EdgeS001G005082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G005082F03LogH0 : Rat := ((315213029084036781058968355613063368618220723081676073583746116779641221778075319951438350656369420989185567324284650586219068 : Rat) / 315021298441792533452923279910455853532426841554977598698711682163344491378667229883177452817986059640304899608368064189453125)
def q11EdgeS001G005082F03LogH1 : Rat := ((59764831583575520517083046766666841854559825805684796357767441932448477054773103472449757584500794061 : Rat) / 179098246384680795560019945664945274269753765337019364557769587615121486811883180708719926742340234375)
def q11EdgeS001G005082F03LogH2 : Rat := ((2265668978410928808506523089480384084061886656051965063938336429016899568608 : Rat) / 11313584903880764003760068271545024751532817217766339402444959870964967703125)
def q11EdgeS001G005082F03LogH3 : Rat := ((306724822233945912423715987775813404582747310759047 : Rat) / 2144027749479968932096007843294370188263023120648125)
def q11EdgeS001G005082F03LogH4 : Rat := ((58131311959032950288789876 : Rat) / 522402243047395740423427275)
def q11EdgeS001G005082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082F03LogP1 : Rat := ((9624254122232249082489 : Rat) / 5276790333812078186095225)
def q11EdgeS001G005082F03LogP2 : Rat := ((92626267409304439263004892175632982326435121 : Rat) / 27844516227012583533714387575251560886532767800625)
def q11EdgeS001G005082F03LogP3 : Rat := ((891458735940984876350065194668008791683255498037940071542435696169 : Rat) / 146929674076373558490390497033052269500426197633329083148635842480064515625)
def q11EdgeS001G005082F03LogP4 : Rat := ((8579625414179973718450872730335643791526789262199829269255137968101735568081532222284641 : Rat) / 775317083916367080346406691190239282553046603190560019730604275390136306544948834236882799750390625)
def q11EdgeS001G005082F03LogP5 : Rat := ((82572495259630179440195084835858563006167173817747271630934977056738786186003433957094209454111099071646751449 : Rat) / 4091185694049253681206795842992933162758790150064644138944307560562915472450223764716590296337481294029933761147637197265625)
def q11EdgeS001G005082F03LogP6 : Rat := ((794698677885498600935773608732091208521396802461300979516001602793461397878566056753957561711398551824498713269409060476347681276561 : Rat) / 21588329124189360108258936160013772741403658582418136638509300748086535380260457808536684476444438607855566647487680842999394968950001662265869140625)
theorem q11EdgeS001G005082F03LogH6_exact : hsum (q11EdgeS001G005082F03LogY ^ 2) 6 0 = q11EdgeS001G005082F03LogH6 := by
  have hBridge1 : q11EdgeS001G005082F03LogY = N3.frac (98103282933) (2297126538485) := rfl
  have hInt2 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98103282933 : Int) * (98103282933 : Int) * (5276790333812078186095225 : Int) = (9624254122232249082489 : Int) * 2297126538485 * 2297126538485 := rfl
  have hBridge6 : (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) = N3.frac (9624254122232249082489) (5276790333812078186095225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F03LogY ^ 2) = (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) := pow_two q11EdgeS001G005082F03LogY
  have hBridge8 : (q11EdgeS001G005082F03LogY ^ 2) = N3.frac (9624254122232249082489) (5276790333812078186095225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G005082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G005082F03LogH5_exact : hsum (q11EdgeS001G005082F03LogY ^ 2) 5 1 = q11EdgeS001G005082F03LogH5 := by
  have hBridge1 : q11EdgeS001G005082F03LogY = N3.frac (98103282933) (2297126538485) := rfl
  have hInt2 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98103282933 : Int) * (98103282933 : Int) * (5276790333812078186095225 : Int) = (9624254122232249082489 : Int) * 2297126538485 * 2297126538485 := rfl
  have hBridge6 : (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) = N3.frac (9624254122232249082489) (5276790333812078186095225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F03LogY ^ 2) = (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) := pow_two q11EdgeS001G005082F03LogY
  have hBridge8 : (q11EdgeS001G005082F03LogY ^ 2) = N3.frac (9624254122232249082489) (5276790333812078186095225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9624254122232249082489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5276790333812078186095225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G005082F03LogY ^ 2) * q11EdgeS001G005082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082F03LogY ^ 2) * q11EdgeS001G005082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082F03LogY ^ 2) * q11EdgeS001G005082F03LogH6)) = q11EdgeS001G005082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F03LogY ^ 2) 5 0 q11EdgeS001G005082F03LogH6 q11EdgeS001G005082F03LogH5 q11EdgeS001G005082F03LogH6_exact hBridge32
theorem q11EdgeS001G005082F03LogH4_exact : hsum (q11EdgeS001G005082F03LogY ^ 2) 4 2 = q11EdgeS001G005082F03LogH4 := by
  have hBridge1 : q11EdgeS001G005082F03LogY = N3.frac (98103282933) (2297126538485) := rfl
  have hInt2 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98103282933 : Int) * (98103282933 : Int) * (5276790333812078186095225 : Int) = (9624254122232249082489 : Int) * 2297126538485 * 2297126538485 := rfl
  have hBridge6 : (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) = N3.frac (9624254122232249082489) (5276790333812078186095225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F03LogY ^ 2) = (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) := pow_two q11EdgeS001G005082F03LogY
  have hBridge8 : (q11EdgeS001G005082F03LogY ^ 2) = N3.frac (9624254122232249082489) (5276790333812078186095225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F03LogH4 = N3.frac (58131311959032950288789876) (522402243047395740423427275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58044693671932860047047475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9624254122232249082489 : Int) * (1 : Int) * (58044693671932860047047475 : Int) = (9624254122232249082489 : Int) * 5276790333812078186095225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G005082F03LogY ^ 2) * q11EdgeS001G005082F03LogH5) = N3.frac (9624254122232249082489) (58044693671932860047047475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58044693671932860047047475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (522402243047395740423427275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58044693671932860047047475 + (9624254122232249082489 : Int) * 9) * (522402243047395740423427275 : Int) = (58131311959032950288789876 : Int) * 9 * 58044693671932860047047475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082F03LogY ^ 2) * q11EdgeS001G005082F03LogH5)) = N3.frac (58131311959032950288789876) (522402243047395740423427275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (522402243047395740423427275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (522402243047395740423427275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58131311959032950288789876 : Int) * 522402243047395740423427275 = (58131311959032950288789876 : Int) * 522402243047395740423427275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082F03LogY ^ 2) * q11EdgeS001G005082F03LogH5)) = q11EdgeS001G005082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F03LogY ^ 2) 4 1 q11EdgeS001G005082F03LogH5 q11EdgeS001G005082F03LogH4 q11EdgeS001G005082F03LogH5_exact hBridge32
theorem q11EdgeS001G005082F03LogH3_exact : hsum (q11EdgeS001G005082F03LogY ^ 2) 3 3 = q11EdgeS001G005082F03LogH3 := by
  have hBridge1 : q11EdgeS001G005082F03LogY = N3.frac (98103282933) (2297126538485) := rfl
  have hInt2 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98103282933 : Int) * (98103282933 : Int) * (5276790333812078186095225 : Int) = (9624254122232249082489 : Int) * 2297126538485 * 2297126538485 := rfl
  have hBridge6 : (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) = N3.frac (9624254122232249082489) (5276790333812078186095225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F03LogY ^ 2) = (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) := pow_two q11EdgeS001G005082F03LogY
  have hBridge8 : (q11EdgeS001G005082F03LogY ^ 2) = N3.frac (9624254122232249082489) (5276790333812078186095225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F03LogH3 = N3.frac (306724822233945912423715987775813404582747310759047) (2144027749479968932096007843294370188263023120648125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F03LogH4 = N3.frac (58131311959032950288789876) (522402243047395740423427275) := rfl
  have hInt19 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (522402243047395740423427275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (306289678497138418870858263327767169751860445806875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9624254122232249082489 : Int) * (58131311959032950288789876 : Int) * (306289678497138418870858263327767169751860445806875 : Int) = (62163390972499078979674921149462118698123564596 : Int) * 5276790333812078186095225 * 522402243047395740423427275 := rfl
  have hBridge23 : ((q11EdgeS001G005082F03LogY ^ 2) * q11EdgeS001G005082F03LogH4) = N3.frac (62163390972499078979674921149462118698123564596) (306289678497138418870858263327767169751860445806875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (306289678497138418870858263327767169751860445806875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2144027749479968932096007843294370188263023120648125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 306289678497138418870858263327767169751860445806875 + (62163390972499078979674921149462118698123564596 : Int) * 7) * (2144027749479968932096007843294370188263023120648125 : Int) = (306724822233945912423715987775813404582747310759047 : Int) * 7 * 306289678497138418870858263327767169751860445806875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082F03LogY ^ 2) * q11EdgeS001G005082F03LogH4)) = N3.frac (306724822233945912423715987775813404582747310759047) (2144027749479968932096007843294370188263023120648125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2144027749479968932096007843294370188263023120648125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2144027749479968932096007843294370188263023120648125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306724822233945912423715987775813404582747310759047 : Int) * 2144027749479968932096007843294370188263023120648125 = (306724822233945912423715987775813404582747310759047 : Int) * 2144027749479968932096007843294370188263023120648125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082F03LogY ^ 2) * q11EdgeS001G005082F03LogH4)) = q11EdgeS001G005082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F03LogY ^ 2) 3 2 q11EdgeS001G005082F03LogH4 q11EdgeS001G005082F03LogH3 q11EdgeS001G005082F03LogH4_exact hBridge32
theorem q11EdgeS001G005082F03LogH2_exact : hsum (q11EdgeS001G005082F03LogY ^ 2) 2 4 = q11EdgeS001G005082F03LogH2 := by
  have hBridge1 : q11EdgeS001G005082F03LogY = N3.frac (98103282933) (2297126538485) := rfl
  have hInt2 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98103282933 : Int) * (98103282933 : Int) * (5276790333812078186095225 : Int) = (9624254122232249082489 : Int) * 2297126538485 * 2297126538485 := rfl
  have hBridge6 : (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) = N3.frac (9624254122232249082489) (5276790333812078186095225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F03LogY ^ 2) = (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) := pow_two q11EdgeS001G005082F03LogY
  have hBridge8 : (q11EdgeS001G005082F03LogY ^ 2) = N3.frac (9624254122232249082489) (5276790333812078186095225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F03LogH2 = N3.frac (2265668978410928808506523089480384084061886656051965063938336429016899568608) (11313584903880764003760068271545024751532817217766339402444959870964967703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F03LogH3 = N3.frac (306724822233945912423715987775813404582747310759047) (2144027749479968932096007843294370188263023120648125) := rfl
  have hInt19 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2144027749479968932096007843294370188263023120648125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11313584903880764003760068271545024751532817217766339402444959870964967703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9624254122232249082489 : Int) * (306724822233945912423715987775813404582747310759047 : Int) * (11313584903880764003760068271545024751532817217766339402444959870964967703125 : Int) = (2951997634776007754509435171379133755323212498697183449344454823906027983 : Int) * 5276790333812078186095225 * 2144027749479968932096007843294370188263023120648125 := rfl
  have hBridge23 : ((q11EdgeS001G005082F03LogY ^ 2) * q11EdgeS001G005082F03LogH3) = N3.frac (2951997634776007754509435171379133755323212498697183449344454823906027983) (11313584903880764003760068271545024751532817217766339402444959870964967703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11313584903880764003760068271545024751532817217766339402444959870964967703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11313584903880764003760068271545024751532817217766339402444959870964967703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11313584903880764003760068271545024751532817217766339402444959870964967703125 + (2951997634776007754509435171379133755323212498697183449344454823906027983 : Int) * 5) * (11313584903880764003760068271545024751532817217766339402444959870964967703125 : Int) = (2265668978410928808506523089480384084061886656051965063938336429016899568608 : Int) * 5 * 11313584903880764003760068271545024751532817217766339402444959870964967703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082F03LogY ^ 2) * q11EdgeS001G005082F03LogH3)) = N3.frac (2265668978410928808506523089480384084061886656051965063938336429016899568608) (11313584903880764003760068271545024751532817217766339402444959870964967703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11313584903880764003760068271545024751532817217766339402444959870964967703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11313584903880764003760068271545024751532817217766339402444959870964967703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2265668978410928808506523089480384084061886656051965063938336429016899568608 : Int) * 11313584903880764003760068271545024751532817217766339402444959870964967703125 = (2265668978410928808506523089480384084061886656051965063938336429016899568608 : Int) * 11313584903880764003760068271545024751532817217766339402444959870964967703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082F03LogY ^ 2) * q11EdgeS001G005082F03LogH3)) = q11EdgeS001G005082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F03LogY ^ 2) 2 3 q11EdgeS001G005082F03LogH3 q11EdgeS001G005082F03LogH2 q11EdgeS001G005082F03LogH3_exact hBridge32
theorem q11EdgeS001G005082F03LogH1_exact : hsum (q11EdgeS001G005082F03LogY ^ 2) 1 5 = q11EdgeS001G005082F03LogH1 := by
  have hBridge1 : q11EdgeS001G005082F03LogY = N3.frac (98103282933) (2297126538485) := rfl
  have hInt2 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98103282933 : Int) * (98103282933 : Int) * (5276790333812078186095225 : Int) = (9624254122232249082489 : Int) * 2297126538485 * 2297126538485 := rfl
  have hBridge6 : (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) = N3.frac (9624254122232249082489) (5276790333812078186095225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F03LogY ^ 2) = (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) := pow_two q11EdgeS001G005082F03LogY
  have hBridge8 : (q11EdgeS001G005082F03LogY ^ 2) = N3.frac (9624254122232249082489) (5276790333812078186095225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F03LogH1 = N3.frac (59764831583575520517083046766666841854559825805684796357767441932448477054773103472449757584500794061) (179098246384680795560019945664945274269753765337019364557769587615121486811883180708719926742340234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F03LogH2 = N3.frac (2265668978410928808506523089480384084061886656051965063938336429016899568608) (11313584903880764003760068271545024751532817217766339402444959870964967703125) := rfl
  have hInt19 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11313584903880764003760068271545024751532817217766339402444959870964967703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59699415461560265186673315221648424756584588445673121519256529205040495603961060236239975580780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9624254122232249082489 : Int) * (2265668978410928808506523089480384084061886656051965063938336429016899568608 : Int) * (59699415461560265186673315221648424756584588445673121519256529205040495603961060236239975580780078125 : Int) = (21805374005085110136577181672805699325079120003891612836970909135993816937347745403260667906905312 : Int) * 5276790333812078186095225 * 11313584903880764003760068271545024751532817217766339402444959870964967703125 := rfl
  have hBridge23 : ((q11EdgeS001G005082F03LogY ^ 2) * q11EdgeS001G005082F03LogH2) = N3.frac (21805374005085110136577181672805699325079120003891612836970909135993816937347745403260667906905312) (59699415461560265186673315221648424756584588445673121519256529205040495603961060236239975580780078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59699415461560265186673315221648424756584588445673121519256529205040495603961060236239975580780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (179098246384680795560019945664945274269753765337019364557769587615121486811883180708719926742340234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59699415461560265186673315221648424756584588445673121519256529205040495603961060236239975580780078125 + (21805374005085110136577181672805699325079120003891612836970909135993816937347745403260667906905312 : Int) * 3) * (179098246384680795560019945664945274269753765337019364557769587615121486811883180708719926742340234375 : Int) = (59764831583575520517083046766666841854559825805684796357767441932448477054773103472449757584500794061 : Int) * 3 * 59699415461560265186673315221648424756584588445673121519256529205040495603961060236239975580780078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082F03LogY ^ 2) * q11EdgeS001G005082F03LogH2)) = N3.frac (59764831583575520517083046766666841854559825805684796357767441932448477054773103472449757584500794061) (179098246384680795560019945664945274269753765337019364557769587615121486811883180708719926742340234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (179098246384680795560019945664945274269753765337019364557769587615121486811883180708719926742340234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (179098246384680795560019945664945274269753765337019364557769587615121486811883180708719926742340234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59764831583575520517083046766666841854559825805684796357767441932448477054773103472449757584500794061 : Int) * 179098246384680795560019945664945274269753765337019364557769587615121486811883180708719926742340234375 = (59764831583575520517083046766666841854559825805684796357767441932448477054773103472449757584500794061 : Int) * 179098246384680795560019945664945274269753765337019364557769587615121486811883180708719926742340234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082F03LogY ^ 2) * q11EdgeS001G005082F03LogH2)) = q11EdgeS001G005082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F03LogY ^ 2) 1 4 q11EdgeS001G005082F03LogH2 q11EdgeS001G005082F03LogH1 q11EdgeS001G005082F03LogH2_exact hBridge32
theorem q11EdgeS001G005082F03LogH0_exact : hsum (q11EdgeS001G005082F03LogY ^ 2) 0 6 = q11EdgeS001G005082F03LogH0 := by
  have hBridge1 : q11EdgeS001G005082F03LogY = N3.frac (98103282933) (2297126538485) := rfl
  have hInt2 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98103282933 : Int) * (98103282933 : Int) * (5276790333812078186095225 : Int) = (9624254122232249082489 : Int) * 2297126538485 * 2297126538485 := rfl
  have hBridge6 : (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) = N3.frac (9624254122232249082489) (5276790333812078186095225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F03LogY ^ 2) = (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) := pow_two q11EdgeS001G005082F03LogY
  have hBridge8 : (q11EdgeS001G005082F03LogY ^ 2) = N3.frac (9624254122232249082489) (5276790333812078186095225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F03LogH0 = N3.frac (315213029084036781058968355613063368618220723081676073583746116779641221778075319951438350656369420989185567324284650586219068) (315021298441792533452923279910455853532426841554977598698711682163344491378667229883177452817986059640304899608368064189453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F03LogH1 = N3.frac (59764831583575520517083046766666841854559825805684796357767441932448477054773103472449757584500794061) (179098246384680795560019945664945274269753765337019364557769587615121486811883180708719926742340234375) := rfl
  have hInt19 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (179098246384680795560019945664945274269753765337019364557769587615121486811883180708719926742340234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (315021298441792533452923279910455853532426841554977598698711682163344491378667229883177452817986059640304899608368064189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9624254122232249082489 : Int) * (59764831583575520517083046766666841854559825805684796357767441932448477054773103472449757584500794061 : Int) * (315021298441792533452923279910455853532426841554977598698711682163344491378667229883177452817986059640304899608368064189453125 : Int) = (191730642244247606045075702607515085793881526698474885034434616296730399408090068260897838383361348880667715916586396765943 : Int) * 5276790333812078186095225 * 179098246384680795560019945664945274269753765337019364557769587615121486811883180708719926742340234375 := rfl
  have hBridge23 : ((q11EdgeS001G005082F03LogY ^ 2) * q11EdgeS001G005082F03LogH1) = N3.frac (191730642244247606045075702607515085793881526698474885034434616296730399408090068260897838383361348880667715916586396765943) (315021298441792533452923279910455853532426841554977598698711682163344491378667229883177452817986059640304899608368064189453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (315021298441792533452923279910455853532426841554977598698711682163344491378667229883177452817986059640304899608368064189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (315021298441792533452923279910455853532426841554977598698711682163344491378667229883177452817986059640304899608368064189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 315021298441792533452923279910455853532426841554977598698711682163344491378667229883177452817986059640304899608368064189453125 + (191730642244247606045075702607515085793881526698474885034434616296730399408090068260897838383361348880667715916586396765943 : Int) * 1) * (315021298441792533452923279910455853532426841554977598698711682163344491378667229883177452817986059640304899608368064189453125 : Int) = (315213029084036781058968355613063368618220723081676073583746116779641221778075319951438350656369420989185567324284650586219068 : Int) * 1 * 315021298441792533452923279910455853532426841554977598698711682163344491378667229883177452817986059640304899608368064189453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082F03LogY ^ 2) * q11EdgeS001G005082F03LogH1)) = N3.frac (315213029084036781058968355613063368618220723081676073583746116779641221778075319951438350656369420989185567324284650586219068) (315021298441792533452923279910455853532426841554977598698711682163344491378667229883177452817986059640304899608368064189453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (315021298441792533452923279910455853532426841554977598698711682163344491378667229883177452817986059640304899608368064189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (315021298441792533452923279910455853532426841554977598698711682163344491378667229883177452817986059640304899608368064189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (315213029084036781058968355613063368618220723081676073583746116779641221778075319951438350656369420989185567324284650586219068 : Int) * 315021298441792533452923279910455853532426841554977598698711682163344491378667229883177452817986059640304899608368064189453125 = (315213029084036781058968355613063368618220723081676073583746116779641221778075319951438350656369420989185567324284650586219068 : Int) * 315021298441792533452923279910455853532426841554977598698711682163344491378667229883177452817986059640304899608368064189453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082F03LogY ^ 2) * q11EdgeS001G005082F03LogH1)) = q11EdgeS001G005082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F03LogY ^ 2) 0 5 q11EdgeS001G005082F03LogH1 q11EdgeS001G005082F03LogH0 q11EdgeS001G005082F03LogH1_exact hBridge32
theorem q11EdgeS001G005082F03LogP0_exact : (q11EdgeS001G005082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G005082F03LogP0 := by
  have hBridge1 : q11EdgeS001G005082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G005082F03LogP1_exact : (q11EdgeS001G005082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G005082F03LogP1 := by
  have hBridge1 : q11EdgeS001G005082F03LogP1 = N3.frac (9624254122232249082489) (5276790333812078186095225) := rfl
  have hBridge2 : q11EdgeS001G005082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082F03LogY = N3.frac (98103282933) (2297126538485) := rfl
  have hInt4 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98103282933 : Int) * (98103282933 : Int) * (5276790333812078186095225 : Int) = (9624254122232249082489 : Int) * 2297126538485 * 2297126538485 := rfl
  have hBridge8 : (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) = N3.frac (9624254122232249082489) (5276790333812078186095225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F03LogY ^ 2) = (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) := pow_two q11EdgeS001G005082F03LogY
  have hBridge10 : (q11EdgeS001G005082F03LogY ^ 2) = N3.frac (9624254122232249082489) (5276790333812078186095225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9624254122232249082489 : Int) * (5276790333812078186095225 : Int) = (9624254122232249082489 : Int) * 1 * 5276790333812078186095225 := rfl
  have hBridge15 : (q11EdgeS001G005082F03LogP0 * (q11EdgeS001G005082F03LogY ^ 2)) = N3.frac (9624254122232249082489) (5276790333812078186095225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9624254122232249082489 : Int) * 5276790333812078186095225 = (9624254122232249082489 : Int) * 5276790333812078186095225 := rfl
  have hBridge19 : (q11EdgeS001G005082F03LogP0 * (q11EdgeS001G005082F03LogY ^ 2)) = q11EdgeS001G005082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F03LogY ^ 2) 0 q11EdgeS001G005082F03LogP0 q11EdgeS001G005082F03LogP1 q11EdgeS001G005082F03LogP0_exact hBridge19
theorem q11EdgeS001G005082F03LogP2_exact : (q11EdgeS001G005082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G005082F03LogP2 := by
  have hBridge1 : q11EdgeS001G005082F03LogP2 = N3.frac (92626267409304439263004892175632982326435121) (27844516227012583533714387575251560886532767800625) := rfl
  have hBridge2 : q11EdgeS001G005082F03LogP1 = N3.frac (9624254122232249082489) (5276790333812078186095225) := rfl
  have hBridge3 : q11EdgeS001G005082F03LogY = N3.frac (98103282933) (2297126538485) := rfl
  have hInt4 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98103282933 : Int) * (98103282933 : Int) * (5276790333812078186095225 : Int) = (9624254122232249082489 : Int) * 2297126538485 * 2297126538485 := rfl
  have hBridge8 : (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) = N3.frac (9624254122232249082489) (5276790333812078186095225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F03LogY ^ 2) = (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) := pow_two q11EdgeS001G005082F03LogY
  have hBridge10 : (q11EdgeS001G005082F03LogY ^ 2) = N3.frac (9624254122232249082489) (5276790333812078186095225) := hBridge9.trans hBridge8
  have hInt11 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27844516227012583533714387575251560886532767800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9624254122232249082489 : Int) * (9624254122232249082489 : Int) * (27844516227012583533714387575251560886532767800625 : Int) = (92626267409304439263004892175632982326435121 : Int) * 5276790333812078186095225 * 5276790333812078186095225 := rfl
  have hBridge15 : (q11EdgeS001G005082F03LogP1 * (q11EdgeS001G005082F03LogY ^ 2)) = N3.frac (92626267409304439263004892175632982326435121) (27844516227012583533714387575251560886532767800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27844516227012583533714387575251560886532767800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27844516227012583533714387575251560886532767800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92626267409304439263004892175632982326435121 : Int) * 27844516227012583533714387575251560886532767800625 = (92626267409304439263004892175632982326435121 : Int) * 27844516227012583533714387575251560886532767800625 := rfl
  have hBridge19 : (q11EdgeS001G005082F03LogP1 * (q11EdgeS001G005082F03LogY ^ 2)) = q11EdgeS001G005082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F03LogY ^ 2) 1 q11EdgeS001G005082F03LogP1 q11EdgeS001G005082F03LogP2 q11EdgeS001G005082F03LogP1_exact hBridge19
theorem q11EdgeS001G005082F03LogP3_exact : (q11EdgeS001G005082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G005082F03LogP3 := by
  have hBridge1 : q11EdgeS001G005082F03LogP3 = N3.frac (891458735940984876350065194668008791683255498037940071542435696169) (146929674076373558490390497033052269500426197633329083148635842480064515625) := rfl
  have hBridge2 : q11EdgeS001G005082F03LogP2 = N3.frac (92626267409304439263004892175632982326435121) (27844516227012583533714387575251560886532767800625) := rfl
  have hBridge3 : q11EdgeS001G005082F03LogY = N3.frac (98103282933) (2297126538485) := rfl
  have hInt4 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98103282933 : Int) * (98103282933 : Int) * (5276790333812078186095225 : Int) = (9624254122232249082489 : Int) * 2297126538485 * 2297126538485 := rfl
  have hBridge8 : (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) = N3.frac (9624254122232249082489) (5276790333812078186095225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F03LogY ^ 2) = (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) := pow_two q11EdgeS001G005082F03LogY
  have hBridge10 : (q11EdgeS001G005082F03LogY ^ 2) = N3.frac (9624254122232249082489) (5276790333812078186095225) := hBridge9.trans hBridge8
  have hInt11 : (27844516227012583533714387575251560886532767800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146929674076373558490390497033052269500426197633329083148635842480064515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92626267409304439263004892175632982326435121 : Int) * (9624254122232249082489 : Int) * (146929674076373558490390497033052269500426197633329083148635842480064515625 : Int) = (891458735940984876350065194668008791683255498037940071542435696169 : Int) * 27844516227012583533714387575251560886532767800625 * 5276790333812078186095225 := rfl
  have hBridge15 : (q11EdgeS001G005082F03LogP2 * (q11EdgeS001G005082F03LogY ^ 2)) = N3.frac (891458735940984876350065194668008791683255498037940071542435696169) (146929674076373558490390497033052269500426197633329083148635842480064515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146929674076373558490390497033052269500426197633329083148635842480064515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146929674076373558490390497033052269500426197633329083148635842480064515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (891458735940984876350065194668008791683255498037940071542435696169 : Int) * 146929674076373558490390497033052269500426197633329083148635842480064515625 = (891458735940984876350065194668008791683255498037940071542435696169 : Int) * 146929674076373558490390497033052269500426197633329083148635842480064515625 := rfl
  have hBridge19 : (q11EdgeS001G005082F03LogP2 * (q11EdgeS001G005082F03LogY ^ 2)) = q11EdgeS001G005082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F03LogY ^ 2) 2 q11EdgeS001G005082F03LogP2 q11EdgeS001G005082F03LogP3 q11EdgeS001G005082F03LogP2_exact hBridge19
theorem q11EdgeS001G005082F03LogP4_exact : (q11EdgeS001G005082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G005082F03LogP4 := by
  have hBridge1 : q11EdgeS001G005082F03LogP4 = N3.frac (8579625414179973718450872730335643791526789262199829269255137968101735568081532222284641) (775317083916367080346406691190239282553046603190560019730604275390136306544948834236882799750390625) := rfl
  have hBridge2 : q11EdgeS001G005082F03LogP3 = N3.frac (891458735940984876350065194668008791683255498037940071542435696169) (146929674076373558490390497033052269500426197633329083148635842480064515625) := rfl
  have hBridge3 : q11EdgeS001G005082F03LogY = N3.frac (98103282933) (2297126538485) := rfl
  have hInt4 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98103282933 : Int) * (98103282933 : Int) * (5276790333812078186095225 : Int) = (9624254122232249082489 : Int) * 2297126538485 * 2297126538485 := rfl
  have hBridge8 : (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) = N3.frac (9624254122232249082489) (5276790333812078186095225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F03LogY ^ 2) = (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) := pow_two q11EdgeS001G005082F03LogY
  have hBridge10 : (q11EdgeS001G005082F03LogY ^ 2) = N3.frac (9624254122232249082489) (5276790333812078186095225) := hBridge9.trans hBridge8
  have hInt11 : (146929674076373558490390497033052269500426197633329083148635842480064515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (775317083916367080346406691190239282553046603190560019730604275390136306544948834236882799750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (891458735940984876350065194668008791683255498037940071542435696169 : Int) * (9624254122232249082489 : Int) * (775317083916367080346406691190239282553046603190560019730604275390136306544948834236882799750390625 : Int) = (8579625414179973718450872730335643791526789262199829269255137968101735568081532222284641 : Int) * 146929674076373558490390497033052269500426197633329083148635842480064515625 * 5276790333812078186095225 := rfl
  have hBridge15 : (q11EdgeS001G005082F03LogP3 * (q11EdgeS001G005082F03LogY ^ 2)) = N3.frac (8579625414179973718450872730335643791526789262199829269255137968101735568081532222284641) (775317083916367080346406691190239282553046603190560019730604275390136306544948834236882799750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (775317083916367080346406691190239282553046603190560019730604275390136306544948834236882799750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (775317083916367080346406691190239282553046603190560019730604275390136306544948834236882799750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8579625414179973718450872730335643791526789262199829269255137968101735568081532222284641 : Int) * 775317083916367080346406691190239282553046603190560019730604275390136306544948834236882799750390625 = (8579625414179973718450872730335643791526789262199829269255137968101735568081532222284641 : Int) * 775317083916367080346406691190239282553046603190560019730604275390136306544948834236882799750390625 := rfl
  have hBridge19 : (q11EdgeS001G005082F03LogP3 * (q11EdgeS001G005082F03LogY ^ 2)) = q11EdgeS001G005082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F03LogY ^ 2) 3 q11EdgeS001G005082F03LogP3 q11EdgeS001G005082F03LogP4 q11EdgeS001G005082F03LogP3_exact hBridge19
theorem q11EdgeS001G005082F03LogP5_exact : (q11EdgeS001G005082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G005082F03LogP5 := by
  have hBridge1 : q11EdgeS001G005082F03LogP5 = N3.frac (82572495259630179440195084835858563006167173817747271630934977056738786186003433957094209454111099071646751449) (4091185694049253681206795842992933162758790150064644138944307560562915472450223764716590296337481294029933761147637197265625) := rfl
  have hBridge2 : q11EdgeS001G005082F03LogP4 = N3.frac (8579625414179973718450872730335643791526789262199829269255137968101735568081532222284641) (775317083916367080346406691190239282553046603190560019730604275390136306544948834236882799750390625) := rfl
  have hBridge3 : q11EdgeS001G005082F03LogY = N3.frac (98103282933) (2297126538485) := rfl
  have hInt4 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98103282933 : Int) * (98103282933 : Int) * (5276790333812078186095225 : Int) = (9624254122232249082489 : Int) * 2297126538485 * 2297126538485 := rfl
  have hBridge8 : (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) = N3.frac (9624254122232249082489) (5276790333812078186095225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F03LogY ^ 2) = (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) := pow_two q11EdgeS001G005082F03LogY
  have hBridge10 : (q11EdgeS001G005082F03LogY ^ 2) = N3.frac (9624254122232249082489) (5276790333812078186095225) := hBridge9.trans hBridge8
  have hInt11 : (775317083916367080346406691190239282553046603190560019730604275390136306544948834236882799750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4091185694049253681206795842992933162758790150064644138944307560562915472450223764716590296337481294029933761147637197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8579625414179973718450872730335643791526789262199829269255137968101735568081532222284641 : Int) * (9624254122232249082489 : Int) * (4091185694049253681206795842992933162758790150064644138944307560562915472450223764716590296337481294029933761147637197265625 : Int) = (82572495259630179440195084835858563006167173817747271630934977056738786186003433957094209454111099071646751449 : Int) * 775317083916367080346406691190239282553046603190560019730604275390136306544948834236882799750390625 * 5276790333812078186095225 := rfl
  have hBridge15 : (q11EdgeS001G005082F03LogP4 * (q11EdgeS001G005082F03LogY ^ 2)) = N3.frac (82572495259630179440195084835858563006167173817747271630934977056738786186003433957094209454111099071646751449) (4091185694049253681206795842992933162758790150064644138944307560562915472450223764716590296337481294029933761147637197265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4091185694049253681206795842992933162758790150064644138944307560562915472450223764716590296337481294029933761147637197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4091185694049253681206795842992933162758790150064644138944307560562915472450223764716590296337481294029933761147637197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82572495259630179440195084835858563006167173817747271630934977056738786186003433957094209454111099071646751449 : Int) * 4091185694049253681206795842992933162758790150064644138944307560562915472450223764716590296337481294029933761147637197265625 = (82572495259630179440195084835858563006167173817747271630934977056738786186003433957094209454111099071646751449 : Int) * 4091185694049253681206795842992933162758790150064644138944307560562915472450223764716590296337481294029933761147637197265625 := rfl
  have hBridge19 : (q11EdgeS001G005082F03LogP4 * (q11EdgeS001G005082F03LogY ^ 2)) = q11EdgeS001G005082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F03LogY ^ 2) 4 q11EdgeS001G005082F03LogP4 q11EdgeS001G005082F03LogP5 q11EdgeS001G005082F03LogP4_exact hBridge19
theorem q11EdgeS001G005082F03LogP6_exact : (q11EdgeS001G005082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G005082F03LogP6 := by
  have hBridge1 : q11EdgeS001G005082F03LogP6 = N3.frac (794698677885498600935773608732091208521396802461300979516001602793461397878566056753957561711398551824498713269409060476347681276561) (21588329124189360108258936160013772741403658582418136638509300748086535380260457808536684476444438607855566647487680842999394968950001662265869140625) := rfl
  have hBridge2 : q11EdgeS001G005082F03LogP5 = N3.frac (82572495259630179440195084835858563006167173817747271630934977056738786186003433957094209454111099071646751449) (4091185694049253681206795842992933162758790150064644138944307560562915472450223764716590296337481294029933761147637197265625) := rfl
  have hBridge3 : q11EdgeS001G005082F03LogY = N3.frac (98103282933) (2297126538485) := rfl
  have hInt4 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98103282933 : Int) * (98103282933 : Int) * (5276790333812078186095225 : Int) = (9624254122232249082489 : Int) * 2297126538485 * 2297126538485 := rfl
  have hBridge8 : (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) = N3.frac (9624254122232249082489) (5276790333812078186095225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F03LogY ^ 2) = (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) := pow_two q11EdgeS001G005082F03LogY
  have hBridge10 : (q11EdgeS001G005082F03LogY ^ 2) = N3.frac (9624254122232249082489) (5276790333812078186095225) := hBridge9.trans hBridge8
  have hInt11 : (4091185694049253681206795842992933162758790150064644138944307560562915472450223764716590296337481294029933761147637197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21588329124189360108258936160013772741403658582418136638509300748086535380260457808536684476444438607855566647487680842999394968950001662265869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82572495259630179440195084835858563006167173817747271630934977056738786186003433957094209454111099071646751449 : Int) * (9624254122232249082489 : Int) * (21588329124189360108258936160013772741403658582418136638509300748086535380260457808536684476444438607855566647487680842999394968950001662265869140625 : Int) = (794698677885498600935773608732091208521396802461300979516001602793461397878566056753957561711398551824498713269409060476347681276561 : Int) * 4091185694049253681206795842992933162758790150064644138944307560562915472450223764716590296337481294029933761147637197265625 * 5276790333812078186095225 := rfl
  have hBridge15 : (q11EdgeS001G005082F03LogP5 * (q11EdgeS001G005082F03LogY ^ 2)) = N3.frac (794698677885498600935773608732091208521396802461300979516001602793461397878566056753957561711398551824498713269409060476347681276561) (21588329124189360108258936160013772741403658582418136638509300748086535380260457808536684476444438607855566647487680842999394968950001662265869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21588329124189360108258936160013772741403658582418136638509300748086535380260457808536684476444438607855566647487680842999394968950001662265869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21588329124189360108258936160013772741403658582418136638509300748086535380260457808536684476444438607855566647487680842999394968950001662265869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (794698677885498600935773608732091208521396802461300979516001602793461397878566056753957561711398551824498713269409060476347681276561 : Int) * 21588329124189360108258936160013772741403658582418136638509300748086535380260457808536684476444438607855566647487680842999394968950001662265869140625 = (794698677885498600935773608732091208521396802461300979516001602793461397878566056753957561711398551824498713269409060476347681276561 : Int) * 21588329124189360108258936160013772741403658582418136638509300748086535380260457808536684476444438607855566647487680842999394968950001662265869140625 := rfl
  have hBridge19 : (q11EdgeS001G005082F03LogP5 * (q11EdgeS001G005082F03LogY ^ 2)) = q11EdgeS001G005082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F03LogY ^ 2) 5 q11EdgeS001G005082F03LogP5 q11EdgeS001G005082F03LogP6 q11EdgeS001G005082F03LogP5_exact hBridge19
def q11EdgeS001G005082F03LogPositive : QI := ⟨((3904587672633 : Rat) / 1099511627776), ((3904587672635 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G005082F03LogPositive_exact : logPos q11EdgeS001G005082F03LogArgument q11EdgeS001G005082F03LogK = q11EdgeS001G005082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G005082F03LogArgument q11EdgeS001G005082F03LogK q11EdgeS001G005082F03LogDown q11EdgeS001G005082F03LogUp q11EdgeS001G005082F03LogY q11EdgeS001G005082F03LogH0 q11EdgeS001G005082F03LogP6 q11EdgeS001G005082F03LogPositive
    q11EdgeS001G005082F03LogDown_exact q11EdgeS001G005082F03LogUp_exact q11EdgeS001G005082F03LogY_exact q11EdgeS001G005082F03LogH0_exact q11EdgeS001G005082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F03LogDown = N3.frac (1197614910709) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G005082F03LogUp = N3.frac (598807455355) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G005082F03LogY = N3.frac (98103282933) (2297126538485) := rfl
  have hBridge7 : q11EdgeS001G005082F03LogH0 = N3.frac (315213029084036781058968355613063368618220723081676073583746116779641221778075319951438350656369420989185567324284650586219068) (315021298441792533452923279910455853532426841554977598698711682163344491378667229883177452817986059640304899608368064189453125) := rfl
  have hBridge8 : q11EdgeS001G005082F03LogP6 = N3.frac (794698677885498600935773608732091208521396802461300979516001602793461397878566056753957561711398551824498713269409060476347681276561) (21588329124189360108258936160013772741403658582418136638509300748086535380260457808536684476444438607855566647487680842999394968950001662265869140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1197614910709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197614910708 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G005082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2297126538485 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2297126538484 rfl
  have hInt15 : (0 : Int) * 2297126538485 ≤ (98103282933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98103282933 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G005082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (315021298441792533452923279910455853532426841554977598698711682163344491378667229883177452817986059640304899608368064189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (723643784838645006629232218684978195583349830242687246120489006876915047831270779154247173124779725930518358227355963431338744276416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98103282933 : Int) * (315213029084036781058968355613063368618220723081676073583746116779641221778075319951438350656369420989185567324284650586219068 : Int) * (723643784838645006629232218684978195583349830242687246120489006876915047831270779154247173124779725930518358227355963431338744276416015625 : Int) = (30923432976399218166006547947802114322411380855525511514642772564473201594324324449380456334748675565871460444454416838288893538723566444 : Int) * 2297126538485 * 315021298441792533452923279910455853532426841554977598698711682163344491378667229883177452817986059640304899608368064189453125 := rfl
  have hBridge21 : (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogH0) = N3.frac (30923432976399218166006547947802114322411380855525511514642772564473201594324324449380456334748675565871460444454416838288893538723566444) (723643784838645006629232218684978195583349830242687246120489006876915047831270779154247173124779725930518358227355963431338744276416015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (723643784838645006629232218684978195583349830242687246120489006876915047831270779154247173124779725930518358227355963431338744276416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (723643784838645006629232218684978195583349830242687246120489006876915047831270779154247173124779725930518358227355963431338744276416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (30923432976399218166006547947802114322411380855525511514642772564473201594324324449380456334748675565871460444454416838288893538723566444 : Int) * (723643784838645006629232218684978195583349830242687246120489006876915047831270779154247173124779725930518358227355963431338744276416015625 : Int) = (61846865952798436332013095895604228644822761711051023029285545128946403188648648898760912669497351131742920888908833676577787077447132888 : Int) * 1 * 723643784838645006629232218684978195583349830242687246120489006876915047831270779154247173124779725930518358227355963431338744276416015625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogH0)) = N3.frac (61846865952798436332013095895604228644822761711051023029285545128946403188648648898760912669497351131742920888908833676577787077447132888) (723643784838645006629232218684978195583349830242687246120489006876915047831270779154247173124779725930518358227355963431338744276416015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21588329124189360108258936160013772741403658582418136638509300748086535380260457808536684476444438607855566647487680842999394968950001662265869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49591123752724016467151994881321035847386035279544936297302623777929844005294188643445262894513447779692350141781592516559646909973441373475792020763887939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98103282933 : Int) * (794698677885498600935773608732091208521396802461300979516001602793461397878566056753957561711398551824498713269409060476347681276561 : Int) * (49591123752724016467151994881321035847386035279544936297302623777929844005294188643445262894513447779692350141781592516559646909973441373475792020763887939453125 : Int) = (77962549243082099425377856898678783226336491096222520776728342639728426678494651842063634244048139820765260628763278513624844330752970404233413 : Int) * 2297126538485 * 21588329124189360108258936160013772741403658582418136638509300748086535380260457808536684476444438607855566647487680842999394968950001662265869140625 := rfl
  have hBridge31 : (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogP6) = N3.frac (77962549243082099425377856898678783226336491096222520776728342639728426678494651842063634244048139820765260628763278513624844330752970404233413) (49591123752724016467151994881321035847386035279544936297302623777929844005294188643445262894513447779692350141781592516559646909973441373475792020763887939453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2297126538485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (98103282933 : Int) * (98103282933 : Int) * (5276790333812078186095225 : Int) = (9624254122232249082489 : Int) * 2297126538485 * 2297126538485 := rfl
  have hBridge36 : (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) = N3.frac (9624254122232249082489) (5276790333812078186095225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G005082F03LogY ^ 2) = (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogY) := pow_two q11EdgeS001G005082F03LogY
  have hBridge38 : (q11EdgeS001G005082F03LogY ^ 2) = N3.frac (9624254122232249082489) (5276790333812078186095225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5276790333812078186095225 - (9624254122232249082489 : Int) * 1) * (5276790333812078186095225 : Int) = (5267166079689845937012736 : Int) * 1 * 5276790333812078186095225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G005082F03LogY ^ 2)) = N3.frac (5267166079689845937012736) (5276790333812078186095225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49591123752724016467151994881321035847386035279544936297302623777929844005294188643445262894513447779692350141781592516559646909973441373475792020763887939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5276790333812078186095225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49500675289356989507216621528878519908116953710891268936535988416238881645653602808536340489091441299809303731064399074810584348667624077303416986009600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5267166079689845937012736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (77962549243082099425377856898678783226336491096222520776728342639728426678494651842063634244048139820765260628763278513624844330752970404233413 : Int) * 5276790333812078186095225 * (49500675289356989507216621528878519908116953710891268936535988416238881645653602808536340489091441299809303731064399074810584348667624077303416986009600000000000 : Int) = (77962549243082099425377856898678783226336491096222520776728342639728426678494651842063634244048139820765260628763278513624844330752970404233413 : Int) * 49591123752724016467151994881321035847386035279544936297302623777929844005294188643445262894513447779692350141781592516559646909973441373475792020763887939453125 * (5267166079689845937012736 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogP6) / ((1 : Rat) - (q11EdgeS001G005082F03LogY ^ 2))) = N3.frac (77962549243082099425377856898678783226336491096222520776728342639728426678494651842063634244048139820765260628763278513624844330752970404233413) (49500675289356989507216621528878519908116953710891268936535988416238881645653602808536340489091441299809303731064399074810584348667624077303416986009600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49500675289356989507216621528878519908116953710891268936535988416238881645653602808536340489091441299809303731064399074810584348667624077303416986009600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24750337644678494753608310764439259954058476855445634468267994208119440822826801404268170244545720649904651865532199537405292174333812038651708493004800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (77962549243082099425377856898678783226336491096222520776728342639728426678494651842063634244048139820765260628763278513624844330752970404233413 : Int) * (24750337644678494753608310764439259954058476855445634468267994208119440822826801404268170244545720649904651865532199537405292174333812038651708493004800000000000 : Int) = (77962549243082099425377856898678783226336491096222520776728342639728426678494651842063634244048139820765260628763278513624844330752970404233413 : Int) * 1 * 49500675289356989507216621528878519908116953710891268936535988416238881645653602808536340489091441299809303731064399074810584348667624077303416986009600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogP6) / ((1 : Rat) - (q11EdgeS001G005082F03LogY ^ 2)))) = N3.frac (77962549243082099425377856898678783226336491096222520776728342639728426678494651842063634244048139820765260628763278513624844330752970404233413) (24750337644678494753608310764439259954058476855445634468267994208119440822826801404268170244545720649904651865532199537405292174333812038651708493004800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G005082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G005082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G005082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G005082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((598807455355 : Int) * 1099511627776 - (1197614910709 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G005082F03LogUp - q11EdgeS001G005082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1197614910709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1197614910709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1197614910709 : Int) = (1 : Int) * 1099511627776 * (1197614910709 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G005082F03LogUp - q11EdgeS001G005082F03LogDown) / q11EdgeS001G005082F03LogDown) = N3.frac (1) (1197614910709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (723643784838645006629232218684978195583349830242687246120489006876915047831270779154247173124779725930518358227355963431338744276416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24750337644678494753608310764439259954058476855445634468267994208119440822826801404268170244545720649904651865532199537405292174333812038651708493004800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (272253714091463442289691418408831859494643245409901979150947936289313849051094815446949872690002927148951170520854194911458213917671932425168793423052800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((61846865952798436332013095895604228644822761711051023029285545128946403188648648898760912669497351131742920888908833676577787077447132888 : Int) * 24750337644678494753608310764439259954058476855445634468267994208119440822826801404268170244545720649904651865532199537405292174333812038651708493004800000000000 - (77962549243082099425377856898678783226336491096222520776728342639728426678494651842063634244048139820765260628763278513624844330752970404233413 : Int) * 723643784838645006629232218684978195583349830242687246120489006876915047831270779154247173124779725930518358227355963431338744276416015625) * (272253714091463442289691418408831859494643245409901979150947936289313849051094815446949872690002927148951170520854194911458213917671932425168793423052800000000000 : Int) = (23268408177264624011464092415630333209877078509642267484984942644252856244105545203126560872145840808250577854662966259615236084664735325056127347667628606322569 : Int) * 723643784838645006629232218684978195583349830242687246120489006876915047831270779154247173124779725930518358227355963431338744276416015625 * 24750337644678494753608310764439259954058476855445634468267994208119440822826801404268170244545720649904651865532199537405292174333812038651708493004800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogP6) / ((1 : Rat) - (q11EdgeS001G005082F03LogY ^ 2))))) = N3.frac (23268408177264624011464092415630333209877078509642267484984942644252856244105545203126560872145840808250577854662966259615236084664735325056127347667628606322569) (272253714091463442289691418408831859494643245409901979150947936289313849051094815446949872690002927148951170520854194911458213917671932425168793423052800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G005082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (272253714091463442289691418408831859494643245409901979150947936289313849051094815446949872690002927148951170520854194911458213917671932425168793423052800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (531745535334889535722053551579749725575475088691214803029195188065066111427919561419823970097661967087795254923543349436441824057952993017907799654400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((23268408177264624011464092415630333209877078509642267484984942644252856244105545203126560872145840808250577854662966259615236084664735325056127347667628606322569 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 272253714091463442289691418408831859494643245409901979150947936289313849051094815446949872690002927148951170520854194911458213917671932425168793423052800000000000) * (531745535334889535722053551579749725575475088691214803029195188065066111427919561419823970097661967087795254923543349436441824057952993017907799654400000000000000000000 : Int) = (1888335702684807246829659359908722083742446989590873395771210679745374560428814475760132561610454774599448306056806469436471573267997028334614468953443127579027035905549 : Int) * 272253714091463442289691418408831859494643245409901979150947936289313849051094815446949872690002927148951170520854194911458213917671932425168793423052800000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogP6) / ((1 : Rat) - (q11EdgeS001G005082F03LogY ^ 2))))) + ((q11EdgeS001G005082F03LogK : Rat) * L2.lo)) = N3.frac (1888335702684807246829659359908722083742446989590873395771210679745374560428814475760132561610454774599448306056806469436471573267997028334614468953443127579027035905549) (531745535334889535722053551579749725575475088691214803029195188065066111427919561419823970097661967087795254923543349436441824057952993017907799654400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (723643784838645006629232218684978195583349830242687246120489006876915047831270779154247173124779725930518358227355963431338744276416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24750337644678494753608310764439259954058476855445634468267994208119440822826801404268170244545720649904651865532199537405292174333812038651708493004800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (54450742818292688457938283681766371898928649081980395830189587257862769810218963089389974538000585429790234104170838982291642783534386485033758684610560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((61846865952798436332013095895604228644822761711051023029285545128946403188648648898760912669497351131742920888908833676577787077447132888 : Int) * 24750337644678494753608310764439259954058476855445634468267994208119440822826801404268170244545720649904651865532199537405292174333812038651708493004800000000000 + (77962549243082099425377856898678783226336491096222520776728342639728426678494651842063634244048139820765260628763278513624844330752970404233413 : Int) * 723643784838645006629232218684978195583349830242687246120489006876915047831270779154247173124779725930518358227355963431338744276416015625) * (54450742818292688457938283681766371898928649081980395830189587257862769810218963089389974538000585429790234104170838982291642783534386485033758684610560000000000 : Int) = (4653681635452925145328035152687304113637986056115099692877549352229662666425816655430389559805636266730106244744408463290193983491372524960540524846595499891531 : Int) * 723643784838645006629232218684978195583349830242687246120489006876915047831270779154247173124779725930518358227355963431338744276416015625 * 24750337644678494753608310764439259954058476855445634468267994208119440822826801404268170244545720649904651865532199537405292174333812038651708493004800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogP6) / ((1 : Rat) - (q11EdgeS001G005082F03LogY ^ 2))))) = N3.frac (4653681635452925145328035152687304113637986056115099692877549352229662666425816655430389559805636266730106244744408463290193983491372524960540524846595499891531) (54450742818292688457938283681766371898928649081980395830189587257862769810218963089389974538000585429790234104170838982291642783534386485033758684610560000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (54450742818292688457938283681766371898928649081980395830189587257862769810218963089389974538000585429790234104170838982291642783534386485033758684610560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1197614910709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (54450742818292688457938283681766371898928649081980395830189587257862769810218963089389974538000585429790234104170838982291642783534386485033758684610560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4653681635452925145328035152687304113637986056115099692877549352229662666425816655430389559805636266730106244744408463290193983491372524960540524846595499891531 : Int) * 1197614910709 + (1 : Int) * 54450742818292688457938283681766371898928649081980395830189587257862769810218963089389974538000585429790234104170838982291642783534386485033758684610560000000000) * (54450742818292688457938283681766371898928649081980395830189587257862769810218963089389974538000585429790234104170838982291642783534386485033758684610560000000000 : Int) = (4653681635498391131373630814444396766647781734857094908062291656635514872653036685277145527404636844896178989705511743080480339905370924567981552082435499891531 : Int) * 54450742818292688457938283681766371898928649081980395830189587257862769810218963089389974538000585429790234104170838982291642783534386485033758684610560000000000 * 1197614910709 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogP6) / ((1 : Rat) - (q11EdgeS001G005082F03LogY ^ 2))))) + ((q11EdgeS001G005082F03LogUp - q11EdgeS001G005082F03LogDown) / q11EdgeS001G005082F03LogDown)) = N3.frac (4653681635498391131373630814444396766647781734857094908062291656635514872653036685277145527404636844896178989705511743080480339905370924567981552082435499891531) (54450742818292688457938283681766371898928649081980395830189587257862769810218963089389974538000585429790234104170838982291642783534386485033758684610560000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G005082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (54450742818292688457938283681766371898928649081980395830189587257862769810218963089389974538000585429790234104170838982291642783534386485033758684610560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (531745535334889535722053551579749725575475088691214803029195188065066111427919561419823970097661967087795254923543349436441824057952993017907799654400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4653681635498391131373630814444396766647781734857094908062291656635514872653036685277145527404636844896178989705511743080480339905370924567981552082435499891531 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 54450742818292688457938283681766371898928649081980395830189587257862769810218963089389974538000585429790234104170838982291642783534386485033758684610560000000000) * (531745535334889535722053551579749725575475088691214803029195188065066111427919561419823970097661967087795254923543349436441824057952993017907799654400000000000000000000 : Int) = (1888335702685251253952247895508427099044810831889090908179022656046105474520444120105260952255245433766372263981249061412119857384142321835280624192374589601021039747571 : Int) * 54450742818292688457938283681766371898928649081980395830189587257862769810218963089389974538000585429790234104170838982291642783534386485033758684610560000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogP6) / ((1 : Rat) - (q11EdgeS001G005082F03LogY ^ 2))))) + ((q11EdgeS001G005082F03LogUp - q11EdgeS001G005082F03LogDown) / q11EdgeS001G005082F03LogDown)) + ((q11EdgeS001G005082F03LogK : Rat) * L2.hi)) = N3.frac (1888335702685251253952247895508427099044810831889090908179022656046105474520444120105260952255245433766372263981249061412119857384142321835280624192374589601021039747571) (531745535334889535722053551579749725575475088691214803029195188065066111427919561419823970097661967087795254923543349436441824057952993017907799654400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (531745535334889535722053551579749725575475088691214803029195188065066111427919561419823970097661967087795254923543349436441824057952993017907799654400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3904587672633 : Int) * 531745535334889535722053551579749725575475088691214803029195188065066111427919561419823970097661967087795254923543349436441824057952993017907799654400000000000000000000 ≤ (1888335702684807246829659359908722083742446989590873395771210679745374560428814475760132561610454774599448306056806469436471573267997028334614468953443127579027035905549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 264192897360786074666451598291762334352469904693771647012989552286396155570875309675611453375466182946060000580618990703115789413634820850330626221254326822579180929024 rfl
  have hInt114 : (1888335702684807246829659359908722083742446989590873395771210679745374560428814475760132561610454774599448306056806469436471573267997028334614468953443127579027035905549 : Int) * 1099511627776 < ((3904587672633 : Int)+1) * 531745535334889535722053551579749725575475088691214803029195188065066111427919561419823970097661967087795254923543349436441824057952993017907799654400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267552637974103461055601953287987391223005183997443156016205635778669955857044251744212516722195784141735254342924358733326034644318172167577173433145673177420819070975 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogP6) / ((1 : Rat) - (q11EdgeS001G005082F03LogY ^ 2))))) + ((q11EdgeS001G005082F03LogK : Rat) * L2.lo))) = N3.frac (3904587672633) 1099511627776 := root129_rdn_cert (3904587672633 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (531745535334889535722053551579749725575475088691214803029195188065066111427919561419823970097661967087795254923543349436441824057952993017907799654400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3904587672635 : Int)-1) * 531745535334889535722053551579749725575475088691214803029195188065066111427919561419823970097661967087795254923543349436441824057952993017907799654400000000000000000000 < (1888335702685251253952247895508427099044810831889090908179022656046105474520444120105260952255245433766372263981249061412119857384142321835280624192374589601021039747571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220638356127355294852183767245069674695892706825380044947976615673456714591026081820775358662381292174673466266716262670911064794399514941464841269005804475786352132095 rfl
  have hInt118 : (1888335702685251253952247895508427099044810831889090908179022656046105474520444120105260952255245433766372263981249061412119857384142321835280624192374589601021039747571 : Int) * 1099511627776 ≤ (3904587672635 : Int) * 531745535334889535722053551579749725575475088691214803029195188065066111427919561419823970097661967087795254923543349436441824057952993017907799654400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 311107179207534240869869784334680050879582381865834758081218572391609396836893479599048611435280674913121788656827086765530759263553478076442958385394195524213647867904 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogP6) / ((1 : Rat) - (q11EdgeS001G005082F03LogY ^ 2))))) + ((q11EdgeS001G005082F03LogUp - q11EdgeS001G005082F03LogDown) / q11EdgeS001G005082F03LogDown)) + ((q11EdgeS001G005082F03LogK : Rat) * L2.hi))) = N3.frac (3904587672635) 1099511627776 := root129_rup_cert (3904587672635 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G005082F03LogPositive.lo = N3.frac (3904587672633) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G005082F03LogPositive.hi = N3.frac (3904587672635) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3904587672633 : Int) * 1099511627776 = (3904587672633 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogP6) / ((1 : Rat) - (q11EdgeS001G005082F03LogY ^ 2))))) + ((q11EdgeS001G005082F03LogK : Rat) * L2.lo))) = q11EdgeS001G005082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3904587672635 : Int) * 1099511627776 = (3904587672635 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G005082F03LogY * q11EdgeS001G005082F03LogP6) / ((1 : Rat) - (q11EdgeS001G005082F03LogY ^ 2))))) + ((q11EdgeS001G005082F03LogUp - q11EdgeS001G005082F03LogDown) / q11EdgeS001G005082F03LogDown)) + ((q11EdgeS001G005082F03LogK : Rat) * L2.hi))) = q11EdgeS001G005082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G005082F03LogValue : QI := ⟨((3904587672633 : Rat) / 1099511627776), ((3904587672635 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G005082F03LogValue_exact : logI q11EdgeS001G005082F03LogArgument = q11EdgeS001G005082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G005082F03LogArgument q11EdgeS001G005082F03LogK q11EdgeS001G005082F03LogPositive q11EdgeS001G005082F03LogValue q11EdgeS001G005082F03LogK_exact q11EdgeS001G005082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F03LogArgument = N3.frac (873505014186662530763654157187180753225069561) (25060980355371287241296828628707514025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25060980355371287241296828628707514025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25060980355371287241296828628707514024999999 rfl
  have hInt7 : (0 : Int) * 25060980355371287241296828628707514025000000 < (873505014186662530763654157187180753225069561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 873505014186662530763654157187180753225069560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G005082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082F03LogPositive.lo = N3.frac (3904587672633) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G005082F03LogPositive.hi = N3.frac (3904587672635) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G005082F03LogValue.lo = N3.frac (3904587672633) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G005082F03LogValue.hi = N3.frac (3904587672635) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3904587672633 : Int) * 1099511627776 = (3904587672633 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G005082F03LogPositive.lo = q11EdgeS001G005082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3904587672635 : Int) * 1099511627776 = (3904587672635 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G005082F03LogPositive.hi = q11EdgeS001G005082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G005082F03AtanMagnitude : Rat := ((29552414758032472486581 : Rat) / 399745113650000000000)
def q11EdgeS001G005082F03AtanReduced : Rat := ((399745113650000000000 : Rat) / 29552414758032472486581)
def q11EdgeS001G005082F03AtanRatio : Rat := ((399745113650000000000 : Rat) / 29552414758032472486581)
def q11EdgeS001G005082F03AtanDown : Rat := ((7436353411 : Rat) / 549755813888)
def q11EdgeS001G005082F03AtanUp : Rat := ((14872706823 : Rat) / 1099511627776)
def q11EdgeS001G005082F03AtanIndex : Nat := 0
theorem q11EdgeS001G005082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G005082F03AtanArgument = q11EdgeS001G005082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G005082F03AtanArgument = N3.frac (29552414758032472486581) (399745113650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt5 : (0 : Int) * 399745113650000000000 ≤ (29552414758032472486581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29552414758032472486581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G005082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G005082F03AtanMagnitude = N3.frac (29552414758032472486581) (399745113650000000000) := rfl
  have hInt8 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29552414758032472486581 : Int) * 399745113650000000000 = (29552414758032472486581 : Int) * 399745113650000000000 := rfl
  have hBridge11 : q11EdgeS001G005082F03AtanArgument = q11EdgeS001G005082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G005082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G005082F03AtanMagnitude = q11EdgeS001G005082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G005082F03AtanMagnitude = N3.frac (29552414758032472486581) (399745113650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt5 : (1 : Int) * 399745113650000000000 < (29552414758032472486581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29152669644382472486580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G005082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29552414758032472486581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29552414758032472486581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 399745113650000000000 * (29552414758032472486581 : Int) = (399745113650000000000 : Int) * 1 * (29552414758032472486581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G005082F03AtanMagnitude) = N3.frac (399745113650000000000) (29552414758032472486581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G005082F03AtanReduced = N3.frac (399745113650000000000) (29552414758032472486581) := rfl
  have hInt14 : (29552414758032472486581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29552414758032472486581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (399745113650000000000 : Int) * 29552414758032472486581 = (399745113650000000000 : Int) * 29552414758032472486581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G005082F03AtanMagnitude) = q11EdgeS001G005082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G005082F03AtanIndex_exact : atIdx q11EdgeS001G005082F03AtanReduced = q11EdgeS001G005082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G005082F03AtanReduced = N3.frac (399745113650000000000) (29552414758032472486581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29552414758032472486581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29552414758032472486580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (399745113650000000000 : Int) * 8 < (1 : Int) * 29552414758032472486581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26354453848832472486580 rfl
  have hBridge13 : q11EdgeS001G005082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G005082F03AtanIndex]
theorem q11EdgeS001G005082F03AtanRatio_exact : (q11EdgeS001G005082F03AtanReduced - (q11EdgeS001G005082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G005082F03AtanReduced * ((q11EdgeS001G005082F03AtanIndex : Rat) / 4)) = q11EdgeS001G005082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G005082F03AtanReduced = N3.frac (399745113650000000000) (29552414758032472486581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G005082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G005082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G005082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G005082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29552414758032472486581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29552414758032472486581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((399745113650000000000 : Int) * 1 - (0 : Int) * 29552414758032472486581) * (29552414758032472486581 : Int) = (399745113650000000000 : Int) * 29552414758032472486581 * 1 := rfl
  have hBridge16 : (q11EdgeS001G005082F03AtanReduced - ((q11EdgeS001G005082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (399745113650000000000) (29552414758032472486581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29552414758032472486581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399745113650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29552414758032472486581 * 1 := rfl
  have hBridge22 : (q11EdgeS001G005082F03AtanReduced * ((q11EdgeS001G005082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G005082F03AtanReduced * ((q11EdgeS001G005082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29552414758032472486581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29552414758032472486581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (399745113650000000000 : Int) * 1 * (29552414758032472486581 : Int) = (399745113650000000000 : Int) * 29552414758032472486581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082F03AtanReduced - ((q11EdgeS001G005082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082F03AtanReduced * ((q11EdgeS001G005082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (399745113650000000000) (29552414758032472486581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G005082F03AtanRatio = N3.frac (399745113650000000000) (29552414758032472486581) := rfl
  have hInt35 : (29552414758032472486581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29552414758032472486581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (399745113650000000000 : Int) * 29552414758032472486581 = (399745113650000000000 : Int) * 29552414758032472486581 := rfl
  have hBridge38 : ((q11EdgeS001G005082F03AtanReduced - ((q11EdgeS001G005082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082F03AtanReduced * ((q11EdgeS001G005082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G005082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G005082F03AtanDown_exact : rdn q11EdgeS001G005082F03AtanRatio = q11EdgeS001G005082F03AtanDown := by
  have hBridge1 : q11EdgeS001G005082F03AtanRatio = N3.frac (399745113650000000000) (29552414758032472486581) := rfl
  have hInt2 : 0 < (29552414758032472486581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14872706822 : Int) * 29552414758032472486581 ≤ (399745113650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26450583893699457844418 rfl
  have hInt4 : (399745113650000000000 : Int) * 1099511627776 < ((14872706822 : Int)+1) * 29552414758032472486581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3101830864333014642162 rfl
  have hBridge5 : (rdn q11EdgeS001G005082F03AtanRatio) = N3.frac (14872706822) 1099511627776 := root129_rdn_cert (14872706822 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082F03AtanDown = N3.frac (7436353411) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14872706822 : Int) * 549755813888 = (7436353411 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G005082F03AtanRatio) = q11EdgeS001G005082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G005082F03AtanUp_exact : rup q11EdgeS001G005082F03AtanRatio = q11EdgeS001G005082F03AtanUp := by
  have hBridge1 : q11EdgeS001G005082F03AtanRatio = N3.frac (399745113650000000000) (29552414758032472486581) := rfl
  have hInt2 : 0 < (29552414758032472486581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14872706823 : Int)-1) * 29552414758032472486581 < (399745113650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26450583893699457844417 rfl
  have hInt4 : (399745113650000000000 : Int) * 1099511627776 ≤ (14872706823 : Int) * 29552414758032472486581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3101830864333014642163 rfl
  have hBridge5 : (rup q11EdgeS001G005082F03AtanRatio) = N3.frac (14872706823) 1099511627776 := root129_rup_cert (14872706823 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082F03AtanUp = N3.frac (14872706823) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14872706823 : Int) * 1099511627776 = (14872706823 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G005082F03AtanRatio) = q11EdgeS001G005082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G005082F03AtanH0 : Rat := ((8737256034260335426656602636332129504837484595625233942187967000362932768560862479687051544308970414280106711185524228877 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G005082F03AtanH1 : Rat := ((9635914930626541312075642085003577491474702879016656161213342897286989190860827030129923561252123 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G005082F03AtanH2 : Rat := ((19129140857433668984724642201497264198431000341279209822658610582501573117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G005082F03AtanH3 : Rat := ((9041754656960892294047050889294358263384883349999 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G005082F03AtanH4 : Rat := ((3324048309771750608427695 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G005082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082F03AtanP1 : Rat := ((55299352053291334921 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G005082F03AtanP2 : Rat := ((3058018337513856579532508761662194076241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G005082F03AtanP3 : Rat := ((169106432631599439288094746912468173339472845012661339711961 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G005082F03AtanP4 : Rat := ((9351476152571011254861069945881153671989596446983534294677769889410671320690081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G005082F03AtanP5 : Rat := ((517130571978982704030930274052364634883805139055558361849288869959484328869098888789856503413618601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G005082F03AtanP6 : Rat := ((28596985557385679661338497165656700354513899133651008992757934457544311735304556444213186861728071921391680658446465521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G005082F03AtanH6_exact : hsum (-q11EdgeS001G005082F03AtanDown ^ 2) 6 0 = q11EdgeS001G005082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G005082F03AtanDown = N3.frac (7436353411) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7436353411 : Int) * (7436353411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55299352053291334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F03AtanDown ^ 2) = (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) := pow_two q11EdgeS001G005082F03AtanDown
  have hBridge8 : (q11EdgeS001G005082F03AtanDown ^ 2) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F03AtanDown ^ 2)) = N3.frac (-55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G005082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G005082F03AtanH5_exact : hsum (-q11EdgeS001G005082F03AtanDown ^ 2) 5 1 = q11EdgeS001G005082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G005082F03AtanDown = N3.frac (7436353411) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7436353411 : Int) * (7436353411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55299352053291334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F03AtanDown ^ 2) = (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) := pow_two q11EdgeS001G005082F03AtanDown
  have hBridge8 : (q11EdgeS001G005082F03AtanDown ^ 2) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F03AtanDown ^ 2)) = N3.frac (-55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-55299352053291334921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F03AtanDown ^ 2)) * q11EdgeS001G005082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082F03AtanDown ^ 2)) * q11EdgeS001G005082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082F03AtanDown ^ 2)) * q11EdgeS001G005082F03AtanH6)) = q11EdgeS001G005082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F03AtanDown ^ 2) 5 0 q11EdgeS001G005082F03AtanH6 q11EdgeS001G005082F03AtanH5 q11EdgeS001G005082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_658423627357b4b6 : q11EdgeS001G005082F03AtanH4 = N3.frac (3324048309771750608427695) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G005082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F03AtanH4_exact : hsum (-q11EdgeS001G005082F03AtanDown ^ 2) 4 2 = q11EdgeS001G005082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G005082F03AtanDown = N3.frac (7436353411) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7436353411 : Int) * (7436353411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55299352053291334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F03AtanDown ^ 2) = (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) := pow_two q11EdgeS001G005082F03AtanDown
  have hBridge8 : (q11EdgeS001G005082F03AtanDown ^ 2) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F03AtanDown ^ 2)) = N3.frac (-55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F03AtanH4 = N3.frac (3324048309771750608427695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_658423627357b4b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-55299352053291334921 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-55299352053291334921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F03AtanDown ^ 2)) * q11EdgeS001G005082F03AtanH5) = N3.frac (-55299352053291334921) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-55299352053291334921 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324048309771750608427695 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082F03AtanDown ^ 2)) * q11EdgeS001G005082F03AtanH5)) = N3.frac (3324048309771750608427695) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324048309771750608427695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324048309771750608427695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082F03AtanDown ^ 2)) * q11EdgeS001G005082F03AtanH5)) = q11EdgeS001G005082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F03AtanDown ^ 2) 4 1 q11EdgeS001G005082F03AtanH5 q11EdgeS001G005082F03AtanH4 q11EdgeS001G005082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8c37641b7d30bea7 : q11EdgeS001G005082F03AtanH3 = N3.frac (9041754656960892294047050889294358263384883349999) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G005082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F03AtanH3_exact : hsum (-q11EdgeS001G005082F03AtanDown ^ 2) 3 3 = q11EdgeS001G005082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G005082F03AtanDown = N3.frac (7436353411) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7436353411 : Int) * (7436353411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55299352053291334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F03AtanDown ^ 2) = (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) := pow_two q11EdgeS001G005082F03AtanDown
  have hBridge8 : (q11EdgeS001G005082F03AtanDown ^ 2) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F03AtanDown ^ 2)) = N3.frac (-55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F03AtanH3 = N3.frac (9041754656960892294047050889294358263384883349999) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8c37641b7d30bea7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F03AtanH4 = N3.frac (3324048309771750608427695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_658423627357b4b6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-55299352053291334921 : Int) * (3324048309771750608427695 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-183817717724216048321287591091845819457037095 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F03AtanDown ^ 2)) * q11EdgeS001G005082F03AtanH4) = N3.frac (-183817717724216048321287591091845819457037095) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-183817717724216048321287591091845819457037095 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041754656960892294047050889294358263384883349999 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082F03AtanDown ^ 2)) * q11EdgeS001G005082F03AtanH4)) = N3.frac (9041754656960892294047050889294358263384883349999) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041754656960892294047050889294358263384883349999 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041754656960892294047050889294358263384883349999 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082F03AtanDown ^ 2)) * q11EdgeS001G005082F03AtanH4)) = q11EdgeS001G005082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F03AtanDown ^ 2) 3 2 q11EdgeS001G005082F03AtanH4 q11EdgeS001G005082F03AtanH3 q11EdgeS001G005082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1633cf2848fb785f : q11EdgeS001G005082F03AtanH2 = N3.frac (19129140857433668984724642201497264198431000341279209822658610582501573117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G005082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F03AtanH2_exact : hsum (-q11EdgeS001G005082F03AtanDown ^ 2) 2 4 = q11EdgeS001G005082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G005082F03AtanDown = N3.frac (7436353411) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7436353411 : Int) * (7436353411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55299352053291334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F03AtanDown ^ 2) = (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) := pow_two q11EdgeS001G005082F03AtanDown
  have hBridge8 : (q11EdgeS001G005082F03AtanDown ^ 2) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F03AtanDown ^ 2)) = N3.frac (-55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F03AtanH2 = N3.frac (19129140857433668984724642201497264198431000341279209822658610582501573117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1633cf2848fb785f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F03AtanH3 = N3.frac (9041754656960892294047050889294358263384883349999) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8c37641b7d30bea7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-55299352053291334921 : Int) * (9041754656960892294047050889294358263384883349999 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-500003173954766808900209746930071152694745915420341650381313174015079 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F03AtanDown ^ 2)) * q11EdgeS001G005082F03AtanH3) = N3.frac (-500003173954766808900209746930071152694745915420341650381313174015079) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-500003173954766808900209746930071152694745915420341650381313174015079 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19129140857433668984724642201497264198431000341279209822658610582501573117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082F03AtanDown ^ 2)) * q11EdgeS001G005082F03AtanH3)) = N3.frac (19129140857433668984724642201497264198431000341279209822658610582501573117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19129140857433668984724642201497264198431000341279209822658610582501573117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19129140857433668984724642201497264198431000341279209822658610582501573117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082F03AtanDown ^ 2)) * q11EdgeS001G005082F03AtanH3)) = q11EdgeS001G005082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F03AtanDown ^ 2) 2 3 q11EdgeS001G005082F03AtanH3 q11EdgeS001G005082F03AtanH2 q11EdgeS001G005082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9ddf04a44a05f8fe : q11EdgeS001G005082F03AtanH1 = N3.frac (9635914930626541312075642085003577491474702879016656161213342897286989190860827030129923561252123) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G005082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F03AtanH1_exact : hsum (-q11EdgeS001G005082F03AtanDown ^ 2) 1 5 = q11EdgeS001G005082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G005082F03AtanDown = N3.frac (7436353411) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7436353411 : Int) * (7436353411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55299352053291334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F03AtanDown ^ 2) = (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) := pow_two q11EdgeS001G005082F03AtanDown
  have hBridge8 : (q11EdgeS001G005082F03AtanDown ^ 2) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F03AtanDown ^ 2)) = N3.frac (-55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F03AtanH1 = N3.frac (9635914930626541312075642085003577491474702879016656161213342897286989190860827030129923561252123) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9ddf04a44a05f8fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F03AtanH2 = N3.frac (19129140857433668984724642201497264198431000341279209822658610582501573117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1633cf2848fb785f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-55299352053291334921 : Int) * (19129140857433668984724642201497264198431000341279209822658610582501573117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-1057829094752223730022253378581463080467915209648328196161231754666212563547326418987416918757 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F03AtanDown ^ 2)) * q11EdgeS001G005082F03AtanH2) = N3.frac (-1057829094752223730022253378581463080467915209648328196161231754666212563547326418987416918757) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-1057829094752223730022253378581463080467915209648328196161231754666212563547326418987416918757 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9635914930626541312075642085003577491474702879016656161213342897286989190860827030129923561252123 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082F03AtanDown ^ 2)) * q11EdgeS001G005082F03AtanH2)) = N3.frac (9635914930626541312075642085003577491474702879016656161213342897286989190860827030129923561252123) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9635914930626541312075642085003577491474702879016656161213342897286989190860827030129923561252123 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9635914930626541312075642085003577491474702879016656161213342897286989190860827030129923561252123 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082F03AtanDown ^ 2)) * q11EdgeS001G005082F03AtanH2)) = q11EdgeS001G005082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F03AtanDown ^ 2) 1 4 q11EdgeS001G005082F03AtanH2 q11EdgeS001G005082F03AtanH1 q11EdgeS001G005082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_094e5e602e8df14c : q11EdgeS001G005082F03AtanH0 = N3.frac (8737256034260335426656602636332129504837484595625233942187967000362932768560862479687051544308970414280106711185524228877) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G005082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F03AtanH0_exact : hsum (-q11EdgeS001G005082F03AtanDown ^ 2) 0 6 = q11EdgeS001G005082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G005082F03AtanDown = N3.frac (7436353411) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7436353411 : Int) * (7436353411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55299352053291334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F03AtanDown ^ 2) = (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) := pow_two q11EdgeS001G005082F03AtanDown
  have hBridge8 : (q11EdgeS001G005082F03AtanDown ^ 2) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F03AtanDown ^ 2)) = N3.frac (-55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F03AtanH0 = N3.frac (8737256034260335426656602636332129504837484595625233942187967000362932768560862479687051544308970414280106711185524228877) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_094e5e602e8df14c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F03AtanH1 = N3.frac (9635914930626541312075642085003577491474702879016656161213342897286989190860827030129923561252123) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9ddf04a44a05f8fe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-55299352053291334921 : Int) * (9635914930626541312075642085003577491474702879016656161213342897286989190860827030129923561252123 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-532859852104283458397296275718292576998384993183510896246544962598491486358945500176140374308478225171111944915287283 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F03AtanDown ^ 2)) * q11EdgeS001G005082F03AtanH1) = N3.frac (-532859852104283458397296275718292576998384993183510896246544962598491486358945500176140374308478225171111944915287283) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-532859852104283458397296275718292576998384993183510896246544962598491486358945500176140374308478225171111944915287283 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737256034260335426656602636332129504837484595625233942187967000362932768560862479687051544308970414280106711185524228877 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082F03AtanDown ^ 2)) * q11EdgeS001G005082F03AtanH1)) = N3.frac (8737256034260335426656602636332129504837484595625233942187967000362932768560862479687051544308970414280106711185524228877) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737256034260335426656602636332129504837484595625233942187967000362932768560862479687051544308970414280106711185524228877 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737256034260335426656602636332129504837484595625233942187967000362932768560862479687051544308970414280106711185524228877 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082F03AtanDown ^ 2)) * q11EdgeS001G005082F03AtanH1)) = q11EdgeS001G005082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F03AtanDown ^ 2) 0 5 q11EdgeS001G005082F03AtanH1 q11EdgeS001G005082F03AtanH0 q11EdgeS001G005082F03AtanH1_exact hBridge33
theorem q11EdgeS001G005082F03AtanP0_exact : (q11EdgeS001G005082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G005082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G005082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_aa98f0a0178a3a6a : q11EdgeS001G005082F03AtanP1 = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G005082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F03AtanP1_exact : (q11EdgeS001G005082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G005082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G005082F03AtanP1 = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aa98f0a0178a3a6a
  have hBridge2 : q11EdgeS001G005082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082F03AtanDown = N3.frac (7436353411) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7436353411 : Int) * (7436353411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55299352053291334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F03AtanDown ^ 2) = (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) := pow_two q11EdgeS001G005082F03AtanDown
  have hBridge10 : (q11EdgeS001G005082F03AtanDown ^ 2) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (55299352053291334921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55299352053291334921 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F03AtanP0 * (q11EdgeS001G005082F03AtanDown ^ 2)) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55299352053291334921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (55299352053291334921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F03AtanP0 * (q11EdgeS001G005082F03AtanDown ^ 2)) = q11EdgeS001G005082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F03AtanDown ^ 2) 0 q11EdgeS001G005082F03AtanP0 q11EdgeS001G005082F03AtanP1 q11EdgeS001G005082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7f269cf783259c59 : q11EdgeS001G005082F03AtanP2 = N3.frac (3058018337513856579532508761662194076241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G005082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F03AtanP2_exact : (q11EdgeS001G005082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G005082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G005082F03AtanP2 = N3.frac (3058018337513856579532508761662194076241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7f269cf783259c59
  have hBridge2 : q11EdgeS001G005082F03AtanP1 = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aa98f0a0178a3a6a
  have hBridge3 : q11EdgeS001G005082F03AtanDown = N3.frac (7436353411) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7436353411 : Int) * (7436353411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55299352053291334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F03AtanDown ^ 2) = (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) := pow_two q11EdgeS001G005082F03AtanDown
  have hBridge10 : (q11EdgeS001G005082F03AtanDown ^ 2) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55299352053291334921 : Int) * (55299352053291334921 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3058018337513856579532508761662194076241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F03AtanP1 * (q11EdgeS001G005082F03AtanDown ^ 2)) = N3.frac (3058018337513856579532508761662194076241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3058018337513856579532508761662194076241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3058018337513856579532508761662194076241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F03AtanP1 * (q11EdgeS001G005082F03AtanDown ^ 2)) = q11EdgeS001G005082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F03AtanDown ^ 2) 1 q11EdgeS001G005082F03AtanP1 q11EdgeS001G005082F03AtanP2 q11EdgeS001G005082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_04038ccfb2505fd9 : q11EdgeS001G005082F03AtanP3 = N3.frac (169106432631599439288094746912468173339472845012661339711961) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G005082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F03AtanP3_exact : (q11EdgeS001G005082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G005082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G005082F03AtanP3 = N3.frac (169106432631599439288094746912468173339472845012661339711961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_04038ccfb2505fd9
  have hBridge2 : q11EdgeS001G005082F03AtanP2 = N3.frac (3058018337513856579532508761662194076241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7f269cf783259c59
  have hBridge3 : q11EdgeS001G005082F03AtanDown = N3.frac (7436353411) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7436353411 : Int) * (7436353411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55299352053291334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F03AtanDown ^ 2) = (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) := pow_two q11EdgeS001G005082F03AtanDown
  have hBridge10 : (q11EdgeS001G005082F03AtanDown ^ 2) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3058018337513856579532508761662194076241 : Int) * (55299352053291334921 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (169106432631599439288094746912468173339472845012661339711961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F03AtanP2 * (q11EdgeS001G005082F03AtanDown ^ 2)) = N3.frac (169106432631599439288094746912468173339472845012661339711961) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (169106432631599439288094746912468173339472845012661339711961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (169106432631599439288094746912468173339472845012661339711961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F03AtanP2 * (q11EdgeS001G005082F03AtanDown ^ 2)) = q11EdgeS001G005082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F03AtanDown ^ 2) 2 q11EdgeS001G005082F03AtanP2 q11EdgeS001G005082F03AtanP3 q11EdgeS001G005082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c492ced8434aac6f : q11EdgeS001G005082F03AtanP4 = N3.frac (9351476152571011254861069945881153671989596446983534294677769889410671320690081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G005082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F03AtanP4_exact : (q11EdgeS001G005082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G005082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G005082F03AtanP4 = N3.frac (9351476152571011254861069945881153671989596446983534294677769889410671320690081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c492ced8434aac6f
  have hBridge2 : q11EdgeS001G005082F03AtanP3 = N3.frac (169106432631599439288094746912468173339472845012661339711961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_04038ccfb2505fd9
  have hBridge3 : q11EdgeS001G005082F03AtanDown = N3.frac (7436353411) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7436353411 : Int) * (7436353411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55299352053291334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F03AtanDown ^ 2) = (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) := pow_two q11EdgeS001G005082F03AtanDown
  have hBridge10 : (q11EdgeS001G005082F03AtanDown ^ 2) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (169106432631599439288094746912468173339472845012661339711961 : Int) * (55299352053291334921 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (9351476152571011254861069945881153671989596446983534294677769889410671320690081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F03AtanP3 * (q11EdgeS001G005082F03AtanDown ^ 2)) = N3.frac (9351476152571011254861069945881153671989596446983534294677769889410671320690081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9351476152571011254861069945881153671989596446983534294677769889410671320690081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (9351476152571011254861069945881153671989596446983534294677769889410671320690081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F03AtanP3 * (q11EdgeS001G005082F03AtanDown ^ 2)) = q11EdgeS001G005082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F03AtanDown ^ 2) 3 q11EdgeS001G005082F03AtanP3 q11EdgeS001G005082F03AtanP4 q11EdgeS001G005082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b56853687a48e7bd : q11EdgeS001G005082F03AtanP5 = N3.frac (517130571978982704030930274052364634883805139055558361849288869959484328869098888789856503413618601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G005082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F03AtanP5_exact : (q11EdgeS001G005082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G005082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G005082F03AtanP5 = N3.frac (517130571978982704030930274052364634883805139055558361849288869959484328869098888789856503413618601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b56853687a48e7bd
  have hBridge2 : q11EdgeS001G005082F03AtanP4 = N3.frac (9351476152571011254861069945881153671989596446983534294677769889410671320690081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c492ced8434aac6f
  have hBridge3 : q11EdgeS001G005082F03AtanDown = N3.frac (7436353411) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7436353411 : Int) * (7436353411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55299352053291334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F03AtanDown ^ 2) = (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) := pow_two q11EdgeS001G005082F03AtanDown
  have hBridge10 : (q11EdgeS001G005082F03AtanDown ^ 2) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9351476152571011254861069945881153671989596446983534294677769889410671320690081 : Int) * (55299352053291334921 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (517130571978982704030930274052364634883805139055558361849288869959484328869098888789856503413618601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F03AtanP4 * (q11EdgeS001G005082F03AtanDown ^ 2)) = N3.frac (517130571978982704030930274052364634883805139055558361849288869959484328869098888789856503413618601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (517130571978982704030930274052364634883805139055558361849288869959484328869098888789856503413618601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (517130571978982704030930274052364634883805139055558361849288869959484328869098888789856503413618601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F03AtanP4 * (q11EdgeS001G005082F03AtanDown ^ 2)) = q11EdgeS001G005082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F03AtanDown ^ 2) 4 q11EdgeS001G005082F03AtanP4 q11EdgeS001G005082F03AtanP5 q11EdgeS001G005082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1f427df3047e0b5d : q11EdgeS001G005082F03AtanP6 = N3.frac (28596985557385679661338497165656700354513899133651008992757934457544311735304556444213186861728071921391680658446465521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G005082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F03AtanP6_exact : (q11EdgeS001G005082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G005082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G005082F03AtanP6 = N3.frac (28596985557385679661338497165656700354513899133651008992757934457544311735304556444213186861728071921391680658446465521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1f427df3047e0b5d
  have hBridge2 : q11EdgeS001G005082F03AtanP5 = N3.frac (517130571978982704030930274052364634883805139055558361849288869959484328869098888789856503413618601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b56853687a48e7bd
  have hBridge3 : q11EdgeS001G005082F03AtanDown = N3.frac (7436353411) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7436353411 : Int) * (7436353411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (55299352053291334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F03AtanDown ^ 2) = (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanDown) := pow_two q11EdgeS001G005082F03AtanDown
  have hBridge10 : (q11EdgeS001G005082F03AtanDown ^ 2) = N3.frac (55299352053291334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (517130571978982704030930274052364634883805139055558361849288869959484328869098888789856503413618601 : Int) * (55299352053291334921 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (28596985557385679661338497165656700354513899133651008992757934457544311735304556444213186861728071921391680658446465521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F03AtanP5 * (q11EdgeS001G005082F03AtanDown ^ 2)) = N3.frac (28596985557385679661338497165656700354513899133651008992757934457544311735304556444213186861728071921391680658446465521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28596985557385679661338497165656700354513899133651008992757934457544311735304556444213186861728071921391680658446465521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (28596985557385679661338497165656700354513899133651008992757934457544311735304556444213186861728071921391680658446465521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F03AtanP5 * (q11EdgeS001G005082F03AtanDown ^ 2)) = q11EdgeS001G005082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F03AtanDown ^ 2) 5 q11EdgeS001G005082F03AtanP5 q11EdgeS001G005082F03AtanP6 q11EdgeS001G005082F03AtanP5_exact hBridge19
def q11EdgeS001G005082F03AtanSeries : QI := ⟨((255280768024779634957086552560476474790474829510473365589015641303415923711994953780158299535492532754556538726899074031014674473183890980152359707943141269 : Rat) / (45045 * 2 ^ 507)), ((255280768041945060182794065101502785292005635929413764626631802794215680697550925862426650748634930460832525497553133836607804496041931284928917199737290859 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G005082F03AtanShifted : QI := ⟨((255280768024779634957086552560476474790474829510473365589015641303415923711994953780158299535492532754556538726899074031014674473183890980152359707943141269 : Rat) / (45045 * 2 ^ 507)), ((255280768041945060182794065101502785292005635929413764626631802794215680697550925862426650748634930460832525497553133836607804496041931284928917199737290859 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G005082F03AtanPositive : QI := ⟨((560594113242864437297489276477169174949220053976124806012529937273916898282220214643031863447327058400003696666330315151376449418876936928485182017000004532712186761038721 : Rat) / (859165191650390625 * 2 ^ 507)), ((560594113243191841802648186002047535797527988728605196360526444760408407971334058222797911367610060862659618671188314677805904452412601373978633706478004609182672399774847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G005082F03AtanValue : QI := ⟨((1712237026343 : Rat) / 1099511627776), ((1712237026345 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7508e38323decd57 : q11EdgeS001G005082F03AtanSeries.lo = N3.frac (255280768024779634957086552560476474790474829510473365589015641303415923711994953780158299535492532754556538726899074031014674473183890980152359707943141269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f69cf6152da0265 : q11EdgeS001G005082F03AtanSeries.hi = N3.frac (255280768041945060182794065101502785292005635929413764626631802794215680697550925862426650748634930460832525497553133836607804496041931284928917199737290859) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F03AtanSeries_exact : atser q11EdgeS001G005082F03AtanRatio = q11EdgeS001G005082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G005082F03AtanRatio q11EdgeS001G005082F03AtanDown q11EdgeS001G005082F03AtanUp q11EdgeS001G005082F03AtanH0 q11EdgeS001G005082F03AtanP6 q11EdgeS001G005082F03AtanSeries
    q11EdgeS001G005082F03AtanDown_exact q11EdgeS001G005082F03AtanUp_exact q11EdgeS001G005082F03AtanH0_exact q11EdgeS001G005082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F03AtanDown = N3.frac (7436353411) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G005082F03AtanUp = N3.frac (14872706823) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G005082F03AtanH0 = N3.frac (8737256034260335426656602636332129504837484595625233942187967000362932768560862479687051544308970414280106711185524228877) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_094e5e602e8df14c
  have hBridge7 : q11EdgeS001G005082F03AtanP6 = N3.frac (28596985557385679661338497165656700354513899133651008992757934457544311735304556444213186861728071921391680658446465521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1f427df3047e0b5d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (7436353411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7436353411 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G005082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (7436353411 : Int) * (8737256034260335426656602636332129504837484595625233942187967000362932768560862479687051544308970414280106711185524228877 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (64973323713152178212021967340360023772191969573337664103662465206304333331451243261922723964054829778129954651168464953232623649447 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanH0) = N3.frac (64973323713152178212021967340360023772191969573337664103662465206304333331451243261922723964054829778129954651168464953232623649447) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7436353411 : Int) * (28596985557385679661338497165656700354513899133651008992757934457544311735304556444213186861728071921391680658446465521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (212657291093982735192147858223445035736294343069435625606887140200674077256479367437766763330391932987094348331461099837982242131 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanP6) = N3.frac (212657291093982735192147858223445035736294343069435625606887140200674077256479367437766763330391932987094348331461099837982242131) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (212657291093982735192147858223445035736294343069435625606887140200674077256479367437766763330391932987094348331461099837982242131 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (212657291093982735192147858223445035736294343069435625606887140200674077256479367437766763330391932987094348331461099837982242131 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanP6) / (13 : Rat)) = N3.frac (212657291093982735192147858223445035736294343069435625606887140200674077256479367437766763330391932987094348331461099837982242131) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((64973323713152178212021967340360023772191969573337664103662465206304333331451243261922723964054829778129954651168464953232623649447 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (212657291093982735192147858223445035736294343069435625606887140200674077256479367437766763330391932987094348331461099837982242131 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (255280768024779634957086552560476474790474829510473365589015641303415923711994953780158299535492532754556538726899074031014674473183890980152359707943141269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanH0) - ((q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanP6) / (13 : Rat))) = N3.frac (255280768024779634957086552560476474790474829510473365589015641303415923711994953780158299535492532754556538726899074031014674473183890980152359707943141269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((64973323713152178212021967340360023772191969573337664103662465206304333331451243261922723964054829778129954651168464953232623649447 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (212657291093982735192147858223445035736294343069435625606887140200674077256479367437766763330391932987094348331461099837982242131 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (255280768024779634957088026275503756090829711095130854063113293823213394900880409508039890206847920156572882450568953647110275037017828005574236924881109099 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanH0) + ((q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanP6) / (13 : Rat))) = N3.frac (255280768024779634957088026275503756090829711095130854063113293823213394900880409508039890206847920156572882450568953647110275037017828005574236924881109099) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14872706823 : Int) * 549755813888 - (7436353411 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G005082F03AtanUp - q11EdgeS001G005082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((255280768024779634957088026275503756090829711095130854063113293823213394900880409508039890206847920156572882450568953647110275037017828005574236924881109099 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (255280768041945060182794065101502785292005635929413764626631802794215680697550925862426650748634930460832525497553133836607804496041931284928917199737290859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanH0) + ((q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G005082F03AtanUp - q11EdgeS001G005082F03AtanDown)) = N3.frac (255280768041945060182794065101502785292005635929413764626631802794215680697550925862426650748634930460832525497553133836607804496041931284928917199737290859) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G005082F03AtanSeries.lo = N3.frac (255280768024779634957086552560476474790474829510473365589015641303415923711994953780158299535492532754556538726899074031014674473183890980152359707943141269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7508e38323decd57
  have hBridge52 : q11EdgeS001G005082F03AtanSeries.hi = N3.frac (255280768041945060182794065101502785292005635929413764626631802794215680697550925862426650748634930460832525497553133836607804496041931284928917199737290859) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f69cf6152da0265
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (255280768024779634957086552560476474790474829510473365589015641303415923711994953780158299535492532754556538726899074031014674473183890980152359707943141269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (255280768024779634957086552560476474790474829510473365589015641303415923711994953780158299535492532754556538726899074031014674473183890980152359707943141269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanH0) - ((q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanP6) / (13 : Rat))) = q11EdgeS001G005082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (255280768041945060182794065101502785292005635929413764626631802794215680697550925862426650748634930460832525497553133836607804496041931284928917199737290859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (255280768041945060182794065101502785292005635929413764626631802794215680697550925862426650748634930460832525497553133836607804496041931284928917199737290859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanH0) + ((q11EdgeS001G005082F03AtanDown * q11EdgeS001G005082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G005082F03AtanUp - q11EdgeS001G005082F03AtanDown)) = q11EdgeS001G005082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e8f1c22f31011890 : q11EdgeS001G005082F03AtanShifted.lo = N3.frac (255280768024779634957086552560476474790474829510473365589015641303415923711994953780158299535492532754556538726899074031014674473183890980152359707943141269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5116901b6e15e09f : q11EdgeS001G005082F03AtanShifted.hi = N3.frac (255280768041945060182794065101502785292005635929413764626631802794215680697550925862426650748634930460832525497553133836607804496041931284928917199737290859) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F03AtanShifted_exact : atanS q11EdgeS001G005082F03AtanReduced = q11EdgeS001G005082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G005082F03AtanReduced q11EdgeS001G005082F03AtanRatio q11EdgeS001G005082F03AtanIndex q11EdgeS001G005082F03AtanSeries q11EdgeS001G005082F03AtanShifted
    q11EdgeS001G005082F03AtanIndex_exact q11EdgeS001G005082F03AtanRatio_exact q11EdgeS001G005082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F03AtanSeries.lo = N3.frac (255280768024779634957086552560476474790474829510473365589015641303415923711994953780158299535492532754556538726899074031014674473183890980152359707943141269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7508e38323decd57
  have hBridge5 : q11EdgeS001G005082F03AtanSeries.hi = N3.frac (255280768041945060182794065101502785292005635929413764626631802794215680697550925862426650748634930460832525497553133836607804496041931284928917199737290859) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f69cf6152da0265
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (255280768024779634957086552560476474790474829510473365589015641303415923711994953780158299535492532754556538726899074031014674473183890980152359707943141269 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (255280768024779634957086552560476474790474829510473365589015641303415923711994953780158299535492532754556538726899074031014674473183890980152359707943141269 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G005082F03AtanSeries.lo) = N3.frac (255280768024779634957086552560476474790474829510473365589015641303415923711994953780158299535492532754556538726899074031014674473183890980152359707943141269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (255280768041945060182794065101502785292005635929413764626631802794215680697550925862426650748634930460832525497553133836607804496041931284928917199737290859 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (255280768041945060182794065101502785292005635929413764626631802794215680697550925862426650748634930460832525497553133836607804496041931284928917199737290859 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G005082F03AtanSeries.hi) = N3.frac (255280768041945060182794065101502785292005635929413764626631802794215680697550925862426650748634930460832525497553133836607804496041931284928917199737290859) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G005082F03AtanShifted.lo = N3.frac (255280768024779634957086552560476474790474829510473365589015641303415923711994953780158299535492532754556538726899074031014674473183890980152359707943141269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8f1c22f31011890
  have hBridge17 : q11EdgeS001G005082F03AtanShifted.hi = N3.frac (255280768041945060182794065101502785292005635929413764626631802794215680697550925862426650748634930460832525497553133836607804496041931284928917199737290859) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5116901b6e15e09f
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (255280768024779634957086552560476474790474829510473365589015641303415923711994953780158299535492532754556538726899074031014674473183890980152359707943141269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (255280768024779634957086552560476474790474829510473365589015641303415923711994953780158299535492532754556538726899074031014674473183890980152359707943141269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G005082F03AtanSeries.lo) = q11EdgeS001G005082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (255280768041945060182794065101502785292005635929413764626631802794215680697550925862426650748634930460832525497553133836607804496041931284928917199737290859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (255280768041945060182794065101502785292005635929413764626631802794215680697550925862426650748634930460832525497553133836607804496041931284928917199737290859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G005082F03AtanSeries.hi) = q11EdgeS001G005082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G005082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4c71146d5de6c860 : q11EdgeS001G005082F03AtanPositive.lo = N3.frac (560594113242864437297489276477169174949220053976124806012529937273916898282220214643031863447327058400003696666330315151376449418876936928485182017000004532712186761038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b106ea823d4ec77 : q11EdgeS001G005082F03AtanPositive.hi = N3.frac (560594113243191841802648186002047535797527988728605196360526444760408407971334058222797911367610060862659618671188314677805904452412601373978633706478004609182672399774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F03AtanPositive_exact : atanP q11EdgeS001G005082F03AtanMagnitude = q11EdgeS001G005082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G005082F03AtanMagnitude q11EdgeS001G005082F03AtanReduced q11EdgeS001G005082F03AtanShifted q11EdgeS001G005082F03AtanPositive
    q11EdgeS001G005082F03AtanReduced_exact q11EdgeS001G005082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F03AtanMagnitude = N3.frac (29552414758032472486581) (399745113650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt7 : (1 : Int) * 399745113650000000000 < (29552414758032472486581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29152669644382472486580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G005082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G005082F03AtanShifted.lo = N3.frac (255280768024779634957086552560476474790474829510473365589015641303415923711994953780158299535492532754556538726899074031014674473183890980152359707943141269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8f1c22f31011890
  have hBridge24 : q11EdgeS001G005082F03AtanShifted.hi = N3.frac (255280768041945060182794065101502785292005635929413764626631802794215680697550925862426650748634930460832525497553133836607804496041931284928917199737290859) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5116901b6e15e09f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (255280768041945060182794065101502785292005635929413764626631802794215680697550925862426650748634930460832525497553133836607804496041931284928917199737290859 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (560594113242864437297489276477169174949220053976124806012529937273916898282220214643031863447327058400003696666330315151376449418876936928485182017000004532712186761038721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082F03AtanShifted.hi) = N3.frac (560594113242864437297489276477169174949220053976124806012529937273916898282220214643031863447327058400003696666330315151376449418876936928485182017000004532712186761038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (255280768024779634957086552560476474790474829510473365589015641303415923711994953780158299535492532754556538726899074031014674473183890980152359707943141269 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (560594113243191841802648186002047535797527988728605196360526444760408407971334058222797911367610060862659618671188314677805904452412601373978633706478004609182672399774847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082F03AtanShifted.lo) = N3.frac (560594113243191841802648186002047535797527988728605196360526444760408407971334058222797911367610060862659618671188314677805904452412601373978633706478004609182672399774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G005082F03AtanPositive.lo = N3.frac (560594113242864437297489276477169174949220053976124806012529937273916898282220214643031863447327058400003696666330315151376449418876936928485182017000004532712186761038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c71146d5de6c860
  have hBridge46 : q11EdgeS001G005082F03AtanPositive.hi = N3.frac (560594113243191841802648186002047535797527988728605196360526444760408407971334058222797911367610060862659618671188314677805904452412601373978633706478004609182672399774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b106ea823d4ec77
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (560594113242864437297489276477169174949220053976124806012529937273916898282220214643031863447327058400003696666330315151376449418876936928485182017000004532712186761038721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (560594113242864437297489276477169174949220053976124806012529937273916898282220214643031863447327058400003696666330315151376449418876936928485182017000004532712186761038721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082F03AtanShifted.hi) = q11EdgeS001G005082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (560594113243191841802648186002047535797527988728605196360526444760408407971334058222797911367610060862659618671188314677805904452412601373978633706478004609182672399774847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (560594113243191841802648186002047535797527988728605196360526444760408407971334058222797911367610060862659618671188314677805904452412601373978633706478004609182672399774847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082F03AtanShifted.lo) = q11EdgeS001G005082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G005082F03AtanValue_exact : atanI q11EdgeS001G005082F03AtanArgument = q11EdgeS001G005082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G005082F03AtanArgument q11EdgeS001G005082F03AtanMagnitude q11EdgeS001G005082F03AtanPositive q11EdgeS001G005082F03AtanValue
    q11EdgeS001G005082F03AtanMagnitude_exact q11EdgeS001G005082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F03AtanArgument = N3.frac (29552414758032472486581) (399745113650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt7 : (0 : Int) * 399745113650000000000 ≤ (29552414758032472486581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29552414758032472486581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G005082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082F03AtanPositive.lo = N3.frac (560594113242864437297489276477169174949220053976124806012529937273916898282220214643031863447327058400003696666330315151376449418876936928485182017000004532712186761038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c71146d5de6c860
  have hBridge10 : q11EdgeS001G005082F03AtanPositive.hi = N3.frac (560594113243191841802648186002047535797527988728605196360526444760408407971334058222797911367610060862659618671188314677805904452412601373978633706478004609182672399774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b106ea823d4ec77
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1712237026343 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (560594113242864437297489276477169174949220053976124806012529937273916898282220214643031863447327058400003696666330315151376449418876936928485182017000004532712186761038721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 240406769881846339388969740344230346049412340794931053325915235419813966321095229883337985046039283908136072517014530042998775179322949881010249314561105742201263275114496 rfl
  have hInt13 : (560594113242864437297489276477169174949220053976124806012529937273916898282220214643031863447327058400003696666330315151376449418876936928485182017000004532712186761038721 : Int) * 1099511627776 < ((1712237026343 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 119578288547552367971245420528814585131248403746108627929638621210777700815253806553959137289947905444553602010636698957514387225729314596741663588914094257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G005082F03AtanPositive.lo) = N3.frac (1712237026343) 1099511627776 := root129_rdn_cert (1712237026343 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1712237026345 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (560594113243191841802648186002047535797527988728605196360526444760408407971334058222797911367610060862659618671188314677805904452412601373978633706478004609182672399774847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 240406771860916033276871884192950969865265241299410418905611528270460160549160439534824387009481550322962837028850538197880695788504180050031492232202047210190240871350271 rfl
  have hInt17 : (560594113243191841802648186002047535797527988728605196360526444760408407971334058222797911367610060862659618671188314677805904452412601373978633706478004609182672399774847 : Int) * 1099511627776 ≤ (1712237026345 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 119578286568482674083343276680093961315395503241629262349942328360131506587188596902472735326505639029726837498800690802632466616548084427720420671273152789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G005082F03AtanPositive.hi) = N3.frac (1712237026345) 1099511627776 := root129_rup_cert (1712237026345 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G005082F03AtanValue.lo = N3.frac (1712237026343) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G005082F03AtanValue.hi = N3.frac (1712237026345) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1712237026343 : Int) * 1099511627776 = (1712237026343 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G005082F03AtanPositive.lo) = q11EdgeS001G005082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1712237026345 : Int) * 1099511627776 = (1712237026345 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G005082F03AtanPositive.hi) = q11EdgeS001G005082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G005082F03 : EV := ⟨⟨((323183981457 : Rat) / 68719476736), ((5170943703319 : Rat) / 1099511627776)⟩, ⟨((3904587672633 : Rat) / 2199023255552), ((3904587672635 : Rat) / 2199023255552)⟩, ⟨((1712237026343 : Rat) / 1099511627776), ((1712237026345 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G005082F03AtU_exact : edge q11EdgeS001G005082F03U q11EdgeS001G005082Y = q11EdgeS001G005082F03 := by
  refine q11Edge082_exact q11EdgeS001G005082F03U q11EdgeS001G005082Y q11EdgeS001G005082F03LogArgument q11EdgeS001G005082F03AtanArgument q11EdgeS001G005082F03LogValue q11EdgeS001G005082F03AtanValue q11EdgeS001G005082F03
    q11EdgeS001G005082F03LogArgument_exact q11EdgeS001G005082F03AtanArgument_exact q11EdgeS001G005082F03LogValue_exact q11EdgeS001G005082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F03U = N3.frac (29552414758032472486581) (5006094321461720845000) := rfl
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
  have hInt18 : (0 : Int) * 5006094321461720845000 ≤ (29552414758032472486581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29552414758032472486581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G005082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001218864292344169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001218864292344168 rfl
  have hInt22 : (0 : Int) * 1001218864292344169 ≤ (79949022730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79949022730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G005082F03LogValue.lo = N3.frac (3904587672633) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G005082F03LogValue.hi = N3.frac (3904587672635) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3904587672633 : Int) * (2199023255552 : Int) = (3904587672633 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F03LogValue.lo) = N3.frac (3904587672633) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3904587672635 : Int) * (2199023255552 : Int) = (3904587672635 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F03LogValue.hi) = N3.frac (3904587672635) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G005082F03AtanValue.lo = N3.frac (1712237026343) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G005082F03AtanValue.hi = N3.frac (1712237026345) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3904587672633 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705564417081 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F03LogValue.lo) - (1 : Rat)) = N3.frac (1705564417081) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29552414758032472486581 : Int) * (1705564417081 : Int) * (11008517832381133795920120381440000 : Int) = (50403547050119595599044693859690061 : Int) * 5006094321461720845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F03LogValue.lo) - (1 : Rat))) = N3.frac (50403547050119595599044693859690061) (11008517832381133795920120381440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79949022730000000 : Int) * (1712237026343 : Int) * (8600404556547760778062594048 : Int) = (1069466226080032154503046875 : Int) * 1001218864292344169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G005082Y * q11EdgeS001G005082F03AtanValue.lo) = N3.frac (1069466226080032154503046875) (8600404556547760778062594048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50403547050119595599044693859690061 : Int) * 8600404556547760778062594048 + (1069466226080032154503046875 : Int) * 11008517832381133795920120381440000) * (11008517832381133795920120381440000 : Int) = (51772463819502036756808593859690061 : Int) * 11008517832381133795920120381440000 * 8600404556547760778062594048 := rfl
  have hBridge57 : ((q11EdgeS001G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F03AtanValue.lo)) = N3.frac (51772463819502036756808593859690061) (11008517832381133795920120381440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3904587672635 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705564417083 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F03LogValue.hi) - (1 : Rat)) = N3.frac (1705564417083) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29552414758032472486581 : Int) * (1705564417083 : Int) * (11008517832381133795920120381440000 : Int) = (50403547050178700428560758804663223 : Int) * 5006094321461720845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F03LogValue.hi) - (1 : Rat))) = N3.frac (50403547050178700428560758804663223) (11008517832381133795920120381440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79949022730000000 : Int) * (1712237026345 : Int) * (8600404556547760778062594048 : Int) = (1069466226081281357983203125 : Int) * 1001218864292344169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G005082Y * q11EdgeS001G005082F03AtanValue.hi) = N3.frac (1069466226081281357983203125) (8600404556547760778062594048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((50403547050178700428560758804663223 : Int) * 8600404556547760778062594048 + (1069466226081281357983203125 : Int) * 11008517832381133795920120381440000) * (11008517832381133795920120381440000 : Int) = (51772463819562740566779258804663223 : Int) * 11008517832381133795920120381440000 * 8600404556547760778062594048 := rfl
  have hBridge77 : ((q11EdgeS001G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F03AtanValue.hi)) = N3.frac (51772463819562740566779258804663223) (11008517832381133795920120381440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11008517832381133795920120381440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5170943703312 : Int) * 11008517832381133795920120381440000 ≤ (51772463819502036756808593859690061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5659826509453563797293889629454336 rfl
  have hInt80 : (51772463819502036756808593859690061 : Int) * 1099511627776 < ((5170943703312 : Int)+1) * 11008517832381133795920120381440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5348691322927569998626230751985663 rfl
  have hBridge81 : (rdn ((q11EdgeS001G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F03AtanValue.lo))) = N3.frac (5170943703312) 1099511627776 := root129_rdn_cert (5170943703312 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11008517832381133795920120381440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5170943703319 : Int)-1) * 11008517832381133795920120381440000 < (51772463819562740566779258804663223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6353264428217553478315986594562047 rfl
  have hInt84 : (51772463819562740566779258804663223 : Int) * 1099511627776 ≤ (5170943703319 : Int) * 11008517832381133795920120381440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4655253404163580317604133786877952 rfl
  have hBridge85 : (rup ((q11EdgeS001G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F03AtanValue.hi))) = N3.frac (5170943703319) 1099511627776 := root129_rup_cert (5170943703319 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G005082F03.g.lo = N3.frac (323183981457) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5170943703312 : Int) * 68719476736 = (323183981457 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F03AtanValue.lo))) = q11EdgeS001G005082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G005082F03.g.hi = N3.frac (5170943703319) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5170943703319 : Int) * 1099511627776 = (5170943703319 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F03AtanValue.hi))) = q11EdgeS001G005082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G005082F03.l.lo = N3.frac (3904587672633) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3904587672633 : Int) * 2199023255552 = (3904587672633 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F03LogValue.lo) = q11EdgeS001G005082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G005082F03.l.hi = N3.frac (3904587672635) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3904587672635 : Int) * 2199023255552 = (3904587672635 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F03LogValue.hi) = q11EdgeS001G005082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G005082F03.a.lo = N3.frac (1712237026343) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1712237026343 : Int) * 1099511627776 = (1712237026343 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G005082F03AtanValue.lo = q11EdgeS001G005082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G005082F03.a.hi = N3.frac (1712237026345) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1712237026345 : Int) * 1099511627776 = (1712237026345 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G005082F03AtanValue.hi = q11EdgeS001G005082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G005082F03_exact : edge (q11EdgeS001G005082X + frequencyEdge 3) q11EdgeS001G005082Y = q11EdgeS001G005082F03 := by
  rw [q11EdgeS001G005082F03U_exact]
  exact q11EdgeS001G005082F03AtU_exact

end Li2Lean.P0.Q11Data
end
