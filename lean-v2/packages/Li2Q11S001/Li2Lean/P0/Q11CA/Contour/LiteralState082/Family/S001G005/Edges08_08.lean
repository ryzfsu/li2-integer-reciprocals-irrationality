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
def q11EdgeS001G005082P08U : Rat := ((5773466731089298472831 : Rat) / 5006094321461720845000)
def q11EdgeS001G005082P08LogArgument : Rat := ((33492714250882001301368245988171948845154561 : Rat) / 25060980355371287241296828628707514025000000)
def q11EdgeS001G005082P08AtanArgument : Rat := ((5773466731089298472831 : Rat) / 399745113650000000000)
theorem q11EdgeS001G005082P08U_exact : q11EdgeS001G005082X - pinnedEdge 8 = q11EdgeS001G005082P08U := by
  have hBridge1 : q11EdgeS001G005082X = N3.frac (12031084632916449529081) (5006094321461720845000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031084632916449529081 : Int) * 32 - (40 : Int) * 5006094321461720845000) * (5006094321461720845000 : Int) = (5773466731089298472831 : Int) * 5006094321461720845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G005082X - pinnedEdge 8) = N3.frac (5773466731089298472831) (5006094321461720845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G005082P08U = N3.frac (5773466731089298472831) (5006094321461720845000) := rfl
  have hInt9 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5773466731089298472831 : Int) * 5006094321461720845000 = (5773466731089298472831 : Int) * 5006094321461720845000 := rfl
  have hBridge12 : (q11EdgeS001G005082X - pinnedEdge 8) = q11EdgeS001G005082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G005082P08LogArgument_exact : q11EdgeS001G005082P08U ^ 2 + q11EdgeS001G005082Y ^ 2 = q11EdgeS001G005082P08LogArgument := by
  have hBridge1 : q11EdgeS001G005082P08U = N3.frac (5773466731089298472831) (5006094321461720845000) := rfl
  have hInt2 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5773466731089298472831 : Int) * (5773466731089298472831 : Int) * (25060980355371287241296828628707514025000000 : Int) = (33332918094994949885045745988171948845154561 : Int) * 5006094321461720845000 * 5006094321461720845000 := rfl
  have hBridge6 : (q11EdgeS001G005082P08U * q11EdgeS001G005082P08U) = N3.frac (33332918094994949885045745988171948845154561) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P08U ^ 2) = (q11EdgeS001G005082P08U * q11EdgeS001G005082P08U) := pow_two q11EdgeS001G005082P08U
  have hBridge8 : (q11EdgeS001G005082P08U ^ 2) = N3.frac (33332918094994949885045745988171948845154561) (25060980355371287241296828628707514025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((33332918094994949885045745988171948845154561 : Int) * 1002439214214851489651873145148300561 + (6391846235482056652900000000000000 : Int) * 25060980355371287241296828628707514025000000) * (25060980355371287241296828628707514025000000 : Int) = (33492714250882001301368245988171948845154561 : Int) * 25060980355371287241296828628707514025000000 * 1002439214214851489651873145148300561 := rfl
  have hBridge21 : ((q11EdgeS001G005082P08U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = N3.frac (33492714250882001301368245988171948845154561) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G005082P08LogArgument = N3.frac (33492714250882001301368245988171948845154561) (25060980355371287241296828628707514025000000) := rfl
  have hInt23 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33492714250882001301368245988171948845154561 : Int) * 25060980355371287241296828628707514025000000 = (33492714250882001301368245988171948845154561 : Int) * 25060980355371287241296828628707514025000000 := rfl
  have hBridge26 : ((q11EdgeS001G005082P08U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = q11EdgeS001G005082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G005082P08AtanArgument_exact : q11EdgeS001G005082P08U / q11EdgeS001G005082Y = q11EdgeS001G005082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G005082P08U = N3.frac (5773466731089298472831) (5006094321461720845000) := rfl
  have hBridge2 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79949022730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5773466731089298472831 : Int) * 1001218864292344169 * (399745113650000000000 : Int) = (5773466731089298472831 : Int) * 5006094321461720845000 * (79949022730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G005082P08U / q11EdgeS001G005082Y) = N3.frac (5773466731089298472831) (399745113650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G005082P08AtanArgument = N3.frac (5773466731089298472831) (399745113650000000000) := rfl
  have hInt10 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5773466731089298472831 : Int) * 399745113650000000000 = (5773466731089298472831 : Int) * 399745113650000000000 := rfl
  have hBridge13 : (q11EdgeS001G005082P08U / q11EdgeS001G005082Y) = q11EdgeS001G005082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G005082P08LogK : Int := 1
def q11EdgeS001G005082P08LogDown : Rat := ((183680108691 : Rat) / 274877906944)
def q11EdgeS001G005082P08LogUp : Rat := ((734720434765 : Rat) / 1099511627776)
def q11EdgeS001G005082P08LogY : Rat := ((-91197798253 : Rat) / 458558015635)
theorem q11EdgeS001G005082P08LogK_exact : logRed q11EdgeS001G005082P08LogArgument = q11EdgeS001G005082P08LogK := by
  have hBridge1 : q11EdgeS001G005082P08LogArgument = N3.frac (33492714250882001301368245988171948845154561) (25060980355371287241296828628707514025000000) := rfl
  have hInt2 : (25060980355371287241296828628707514025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11762319346971198041860809840894610250816959 : Int) * 33492714250882001301368245988171948845154561 + (15719736228566657063209800717880929622894755 : Int) * 25060980355371287241296828628707514025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G005082P08LogArgument.num = (33492714250882001301368245988171948845154561 : Int) ∧ q11EdgeS001G005082P08LogArgument.den = (25060980355371287241296828628707514025000000 : Nat) := N3.canonical hInt2 (-11762319346971198041860809840894610250816959) (15719736228566657063209800717880929622894755) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33492714250882001301368245988171948845154561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33492714250882001301368245988171948845154561 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33492714250882001301368245988171948845154561 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25060980355371287241296828628707514025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25060980355371287241296828628707514025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25060980355371287241296828628707514025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33492714250882001301368245988171948845154561 : Int) * 1 * (25060980355371287241296828628707514025000000 : Int) = (33492714250882001301368245988171948845154561 : Int) * 25060980355371287241296828628707514025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G005082P08LogArgument / pow2z (0 : Int)) = N3.frac (33492714250882001301368245988171948845154561) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25060980355371287241296828628707514025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25060980355371287241296828628707514024999999 rfl
  have hInt41 : (4 : Int) * 25060980355371287241296828628707514025000000 < (33492714250882001301368245988171948845154561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234221331160854938917423449685790435463682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G005082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G005082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G005082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33492714250882001301368245988171948845154561 : Int) - (Nat.log2 25060980355371287241296828628707514025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G005082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G005082P08LogDown_exact : rdn (q11EdgeS001G005082P08LogArgument / pow2z q11EdgeS001G005082P08LogK) = q11EdgeS001G005082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G005082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G005082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P08LogArgument = N3.frac (33492714250882001301368245988171948845154561) (25060980355371287241296828628707514025000000) := rfl
  have hInt10 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50121960710742574482593657257415028050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33492714250882001301368245988171948845154561 : Int) * 1 * (50121960710742574482593657257415028050000000 : Int) = (33492714250882001301368245988171948845154561 : Int) * 25060980355371287241296828628707514025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P08LogArgument / pow2z q11EdgeS001G005082P08LogK) = N3.frac (33492714250882001301368245988171948845154561) (50121960710742574482593657257415028050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50121960710742574482593657257415028050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734720434764 : Int) * 50121960710742574482593657257415028050000000 ≤ (33492714250882001301368245988171948845154561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2790925432086271936147845634839605220686336 rfl
  have hInt18 : (33492714250882001301368245988171948845154561 : Int) * 1099511627776 < ((734720434764 : Int)+1) * 50121960710742574482593657257415028050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47331035278656302546445811622575422829313663 rfl
  have hBridge19 : (rdn (q11EdgeS001G005082P08LogArgument / pow2z q11EdgeS001G005082P08LogK)) = N3.frac (734720434764) 1099511627776 := root129_rdn_cert (734720434764 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082P08LogDown = N3.frac (183680108691) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734720434764 : Int) * 274877906944 = (183680108691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G005082P08LogArgument / pow2z q11EdgeS001G005082P08LogK)) = q11EdgeS001G005082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082P08LogUp_exact : rup (q11EdgeS001G005082P08LogArgument / pow2z q11EdgeS001G005082P08LogK) = q11EdgeS001G005082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G005082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G005082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P08LogArgument = N3.frac (33492714250882001301368245988171948845154561) (25060980355371287241296828628707514025000000) := rfl
  have hInt10 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50121960710742574482593657257415028050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33492714250882001301368245988171948845154561 : Int) * 1 * (50121960710742574482593657257415028050000000 : Int) = (33492714250882001301368245988171948845154561 : Int) * 25060980355371287241296828628707514025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P08LogArgument / pow2z q11EdgeS001G005082P08LogK) = N3.frac (33492714250882001301368245988171948845154561) (50121960710742574482593657257415028050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50121960710742574482593657257415028050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734720434765 : Int)-1) * 50121960710742574482593657257415028050000000 < (33492714250882001301368245988171948845154561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2790925432086271936147845634839605220686335 rfl
  have hInt18 : (33492714250882001301368245988171948845154561 : Int) * 1099511627776 ≤ (734720434765 : Int) * 50121960710742574482593657257415028050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47331035278656302546445811622575422829313664 rfl
  have hBridge19 : (rup (q11EdgeS001G005082P08LogArgument / pow2z q11EdgeS001G005082P08LogK)) = N3.frac (734720434765) 1099511627776 := root129_rup_cert (734720434765 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082P08LogUp = N3.frac (734720434765) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734720434765 : Int) * 1099511627776 = (734720434765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G005082P08LogArgument / pow2z q11EdgeS001G005082P08LogK)) = q11EdgeS001G005082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082P08LogY_exact : logCoordinate q11EdgeS001G005082P08LogDown = q11EdgeS001G005082P08LogY := by
  have hBridge1 : q11EdgeS001G005082P08LogDown = N3.frac (183680108691) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((183680108691 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-91197798253 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G005082P08LogDown - (1 : Rat)) = N3.frac (-91197798253) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((183680108691 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (458558015635 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G005082P08LogDown + (1 : Rat)) = N3.frac (458558015635) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-91197798253 : Int) * 274877906944 * (458558015635 : Int) = (-91197798253 : Int) * 274877906944 * (458558015635 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G005082P08LogDown - (1 : Rat)) / (q11EdgeS001G005082P08LogDown + (1 : Rat))) = N3.frac (-91197798253) (458558015635) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G005082P08LogDown = ((q11EdgeS001G005082P08LogDown - (1 : Rat)) / (q11EdgeS001G005082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G005082P08LogDown = N3.frac (-91197798253) (458558015635) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G005082P08LogY = N3.frac (-91197798253) (458558015635) := rfl
  have hInt23 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-91197798253 : Int) * 458558015635 = (-91197798253 : Int) * 458558015635 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G005082P08LogDown = q11EdgeS001G005082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G005082P08LogH0 : Rat := ((288737111979575022640184837148869246682837287448933681782077066572043519829884531365416985228864102678274245252930520412 : Rat) / 284889293464241020772806990148305352122517022704700892382260661767116529852268110818701565455932709642410245730048828125)
def q11EdgeS001G005082P08LogH1 : Rat := ((462642869662352436535848799158307316253254039332766159132987000309032695523189619309660188095143 : Rat) / 1354838562690634000195987306373351801561027077048500211110564705306292926653173436721554895703125)
def q11EdgeS001G005082P08LogH2 : Rat := ((1326195082125083212450413040935296493300760091589526197099740693539350752 : Rat) / 6443160810408004502427879252016413161732917322005032688654294021835578125)
def q11EdgeS001G005082P08LogH3 : Rat := ((4516381698502657485984903790003858142931205319903 : Rat) / 30641526136023469321231504546032147589695540133125)
def q11EdgeS001G005082P08LogH4 : Rat := ((2387883336389951957653556 : Rat) / 20817269916607781540869275)
def q11EdgeS001G005082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082P08LogP1 : Rat := ((8317038406194889852009 : Rat) / 210275453703108904453225)
def q11EdgeS001G005082P08LogP2 : Rat := ((69173127850120833604235000569724089921336081 : Rat) / 44215766430048296278833339893264282236212900625)
def q11EdgeS001G005082P08LogP3 : Rat := ((575315561006084325476867589581724210035841263081258283277642036729 : Rat) / 9297490346909097406100835861495545687926287621940884110612256885765625)
def q11EdgeS001G005082P08LogP4 : Rat := ((4784921616569162499208662592468607043454573203071312577173498442764640669970592152438561 : Rat) / 1955034000996585858868668551765298414950977023158008962641507511264491957652486921676125390625)
def q11EdgeS001G005082P08LogP5 : Rat := ((39796376855637863126901220511240779961990817350959780664843650686293432773962178599382349707344613921754919049 : Rat) / 411095661564561357536518023302027925140717204480087867795469930399879552456375340286726645679556579570577555166015625)
def q11EdgeS001G005082P08LogP6 : Rat := ((330987994735745535250098358662363298509470039055021799789386357811033216877997574600560369730304867297749016917528053173027385019441 : Rat) / 86443326750867848430418783943350126387238095451089431668336576512570726848219040481918578791107383801134786740141031987604921580742431640625)
theorem q11EdgeS001G005082P08LogH6_exact : hsum (q11EdgeS001G005082P08LogY ^ 2) 6 0 = q11EdgeS001G005082P08LogH6 := by
  have hBridge1 : q11EdgeS001G005082P08LogY = N3.frac (-91197798253) (458558015635) := rfl
  have hInt2 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91197798253 : Int) * (-91197798253 : Int) * (210275453703108904453225 : Int) = (8317038406194889852009 : Int) * 458558015635 * 458558015635 := rfl
  have hBridge6 : (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) = N3.frac (8317038406194889852009) (210275453703108904453225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P08LogY ^ 2) = (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) := pow_two q11EdgeS001G005082P08LogY
  have hBridge8 : (q11EdgeS001G005082P08LogY ^ 2) = N3.frac (8317038406194889852009) (210275453703108904453225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G005082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G005082P08LogH5_exact : hsum (q11EdgeS001G005082P08LogY ^ 2) 5 1 = q11EdgeS001G005082P08LogH5 := by
  have hBridge1 : q11EdgeS001G005082P08LogY = N3.frac (-91197798253) (458558015635) := rfl
  have hInt2 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91197798253 : Int) * (-91197798253 : Int) * (210275453703108904453225 : Int) = (8317038406194889852009 : Int) * 458558015635 * 458558015635 := rfl
  have hBridge6 : (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) = N3.frac (8317038406194889852009) (210275453703108904453225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P08LogY ^ 2) = (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) := pow_two q11EdgeS001G005082P08LogY
  have hBridge8 : (q11EdgeS001G005082P08LogY ^ 2) = N3.frac (8317038406194889852009) (210275453703108904453225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8317038406194889852009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 210275453703108904453225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G005082P08LogY ^ 2) * q11EdgeS001G005082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082P08LogY ^ 2) * q11EdgeS001G005082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082P08LogY ^ 2) * q11EdgeS001G005082P08LogH6)) = q11EdgeS001G005082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P08LogY ^ 2) 5 0 q11EdgeS001G005082P08LogH6 q11EdgeS001G005082P08LogH5 q11EdgeS001G005082P08LogH6_exact hBridge32
theorem q11EdgeS001G005082P08LogH4_exact : hsum (q11EdgeS001G005082P08LogY ^ 2) 4 2 = q11EdgeS001G005082P08LogH4 := by
  have hBridge1 : q11EdgeS001G005082P08LogY = N3.frac (-91197798253) (458558015635) := rfl
  have hInt2 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91197798253 : Int) * (-91197798253 : Int) * (210275453703108904453225 : Int) = (8317038406194889852009 : Int) * 458558015635 * 458558015635 := rfl
  have hBridge6 : (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) = N3.frac (8317038406194889852009) (210275453703108904453225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P08LogY ^ 2) = (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) := pow_two q11EdgeS001G005082P08LogY
  have hBridge8 : (q11EdgeS001G005082P08LogY ^ 2) = N3.frac (8317038406194889852009) (210275453703108904453225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P08LogH4 = N3.frac (2387883336389951957653556) (20817269916607781540869275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2313029990734197948985475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8317038406194889852009 : Int) * (1 : Int) * (2313029990734197948985475 : Int) = (8317038406194889852009 : Int) * 210275453703108904453225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G005082P08LogY ^ 2) * q11EdgeS001G005082P08LogH5) = N3.frac (8317038406194889852009) (2313029990734197948985475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2313029990734197948985475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20817269916607781540869275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2313029990734197948985475 + (8317038406194889852009 : Int) * 9) * (20817269916607781540869275 : Int) = (2387883336389951957653556 : Int) * 9 * 2313029990734197948985475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082P08LogY ^ 2) * q11EdgeS001G005082P08LogH5)) = N3.frac (2387883336389951957653556) (20817269916607781540869275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20817269916607781540869275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20817269916607781540869275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2387883336389951957653556 : Int) * 20817269916607781540869275 = (2387883336389951957653556 : Int) * 20817269916607781540869275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082P08LogY ^ 2) * q11EdgeS001G005082P08LogH5)) = q11EdgeS001G005082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P08LogY ^ 2) 4 1 q11EdgeS001G005082P08LogH5 q11EdgeS001G005082P08LogH4 q11EdgeS001G005082P08LogH5_exact hBridge32
theorem q11EdgeS001G005082P08LogH3_exact : hsum (q11EdgeS001G005082P08LogY ^ 2) 3 3 = q11EdgeS001G005082P08LogH3 := by
  have hBridge1 : q11EdgeS001G005082P08LogY = N3.frac (-91197798253) (458558015635) := rfl
  have hInt2 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91197798253 : Int) * (-91197798253 : Int) * (210275453703108904453225 : Int) = (8317038406194889852009 : Int) * 458558015635 * 458558015635 := rfl
  have hBridge6 : (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) = N3.frac (8317038406194889852009) (210275453703108904453225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P08LogY ^ 2) = (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) := pow_two q11EdgeS001G005082P08LogY
  have hBridge8 : (q11EdgeS001G005082P08LogY ^ 2) = N3.frac (8317038406194889852009) (210275453703108904453225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P08LogH3 = N3.frac (4516381698502657485984903790003858142931205319903) (30641526136023469321231504546032147589695540133125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P08LogH4 = N3.frac (2387883336389951957653556) (20817269916607781540869275) := rfl
  have hInt19 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20817269916607781540869275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4377360876574781331604500649433163941385077161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8317038406194889852009 : Int) * (2387883336389951957653556 : Int) * (4377360876574781331604500649433163941385077161875 : Int) = (19860117418268022054343305795813457363732594004 : Int) * 210275453703108904453225 * 20817269916607781540869275 := rfl
  have hBridge23 : ((q11EdgeS001G005082P08LogY ^ 2) * q11EdgeS001G005082P08LogH4) = N3.frac (19860117418268022054343305795813457363732594004) (4377360876574781331604500649433163941385077161875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4377360876574781331604500649433163941385077161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30641526136023469321231504546032147589695540133125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4377360876574781331604500649433163941385077161875 + (19860117418268022054343305795813457363732594004 : Int) * 7) * (30641526136023469321231504546032147589695540133125 : Int) = (4516381698502657485984903790003858142931205319903 : Int) * 7 * 4377360876574781331604500649433163941385077161875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082P08LogY ^ 2) * q11EdgeS001G005082P08LogH4)) = N3.frac (4516381698502657485984903790003858142931205319903) (30641526136023469321231504546032147589695540133125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30641526136023469321231504546032147589695540133125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30641526136023469321231504546032147589695540133125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4516381698502657485984903790003858142931205319903 : Int) * 30641526136023469321231504546032147589695540133125 = (4516381698502657485984903790003858142931205319903 : Int) * 30641526136023469321231504546032147589695540133125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082P08LogY ^ 2) * q11EdgeS001G005082P08LogH4)) = q11EdgeS001G005082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P08LogY ^ 2) 3 2 q11EdgeS001G005082P08LogH4 q11EdgeS001G005082P08LogH3 q11EdgeS001G005082P08LogH4_exact hBridge32
theorem q11EdgeS001G005082P08LogH2_exact : hsum (q11EdgeS001G005082P08LogY ^ 2) 2 4 = q11EdgeS001G005082P08LogH2 := by
  have hBridge1 : q11EdgeS001G005082P08LogY = N3.frac (-91197798253) (458558015635) := rfl
  have hInt2 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91197798253 : Int) * (-91197798253 : Int) * (210275453703108904453225 : Int) = (8317038406194889852009 : Int) * 458558015635 * 458558015635 := rfl
  have hBridge6 : (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) = N3.frac (8317038406194889852009) (210275453703108904453225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P08LogY ^ 2) = (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) := pow_two q11EdgeS001G005082P08LogY
  have hBridge8 : (q11EdgeS001G005082P08LogY ^ 2) = N3.frac (8317038406194889852009) (210275453703108904453225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P08LogH2 = N3.frac (1326195082125083212450413040935296493300760091589526197099740693539350752) (6443160810408004502427879252016413161732917322005032688654294021835578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P08LogH3 = N3.frac (4516381698502657485984903790003858142931205319903) (30641526136023469321231504546032147589695540133125) := rfl
  have hInt19 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30641526136023469321231504546032147589695540133125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6443160810408004502427879252016413161732917322005032688654294021835578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8317038406194889852009 : Int) * (4516381698502657485984903790003858142931205319903 : Int) * (6443160810408004502427879252016413161732917322005032688654294021835578125 : Int) = (37562920043482311964837190532013860954176627188519659368881889172235127 : Int) * 210275453703108904453225 * 30641526136023469321231504546032147589695540133125 := rfl
  have hBridge23 : ((q11EdgeS001G005082P08LogY ^ 2) * q11EdgeS001G005082P08LogH3) = N3.frac (37562920043482311964837190532013860954176627188519659368881889172235127) (6443160810408004502427879252016413161732917322005032688654294021835578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6443160810408004502427879252016413161732917322005032688654294021835578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6443160810408004502427879252016413161732917322005032688654294021835578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6443160810408004502427879252016413161732917322005032688654294021835578125 + (37562920043482311964837190532013860954176627188519659368881889172235127 : Int) * 5) * (6443160810408004502427879252016413161732917322005032688654294021835578125 : Int) = (1326195082125083212450413040935296493300760091589526197099740693539350752 : Int) * 5 * 6443160810408004502427879252016413161732917322005032688654294021835578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082P08LogY ^ 2) * q11EdgeS001G005082P08LogH3)) = N3.frac (1326195082125083212450413040935296493300760091589526197099740693539350752) (6443160810408004502427879252016413161732917322005032688654294021835578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6443160810408004502427879252016413161732917322005032688654294021835578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6443160810408004502427879252016413161732917322005032688654294021835578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1326195082125083212450413040935296493300760091589526197099740693539350752 : Int) * 6443160810408004502427879252016413161732917322005032688654294021835578125 = (1326195082125083212450413040935296493300760091589526197099740693539350752 : Int) * 6443160810408004502427879252016413161732917322005032688654294021835578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082P08LogY ^ 2) * q11EdgeS001G005082P08LogH3)) = q11EdgeS001G005082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P08LogY ^ 2) 2 3 q11EdgeS001G005082P08LogH3 q11EdgeS001G005082P08LogH2 q11EdgeS001G005082P08LogH3_exact hBridge32
theorem q11EdgeS001G005082P08LogH1_exact : hsum (q11EdgeS001G005082P08LogY ^ 2) 1 5 = q11EdgeS001G005082P08LogH1 := by
  have hBridge1 : q11EdgeS001G005082P08LogY = N3.frac (-91197798253) (458558015635) := rfl
  have hInt2 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91197798253 : Int) * (-91197798253 : Int) * (210275453703108904453225 : Int) = (8317038406194889852009 : Int) * 458558015635 * 458558015635 := rfl
  have hBridge6 : (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) = N3.frac (8317038406194889852009) (210275453703108904453225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P08LogY ^ 2) = (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) := pow_two q11EdgeS001G005082P08LogY
  have hBridge8 : (q11EdgeS001G005082P08LogY ^ 2) = N3.frac (8317038406194889852009) (210275453703108904453225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P08LogH1 = N3.frac (462642869662352436535848799158307316253254039332766159132987000309032695523189619309660188095143) (1354838562690634000195987306373351801561027077048500211110564705306292926653173436721554895703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P08LogH2 = N3.frac (1326195082125083212450413040935296493300760091589526197099740693539350752) (6443160810408004502427879252016413161732917322005032688654294021835578125) := rfl
  have hInt19 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6443160810408004502427879252016413161732917322005032688654294021835578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1354838562690634000195987306373351801561027077048500211110564705306292926653173436721554895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8317038406194889852009 : Int) * (1326195082125083212450413040935296493300760091589526197099740693539350752 : Int) * (1354838562690634000195987306373351801561027077048500211110564705306292926653173436721554895703125 : Int) = (11030015432141103137186363700523382399578346983266088762798765206935053305465140402475222860768 : Int) * 210275453703108904453225 * 6443160810408004502427879252016413161732917322005032688654294021835578125 := rfl
  have hBridge23 : ((q11EdgeS001G005082P08LogY ^ 2) * q11EdgeS001G005082P08LogH2) = N3.frac (11030015432141103137186363700523382399578346983266088762798765206935053305465140402475222860768) (1354838562690634000195987306373351801561027077048500211110564705306292926653173436721554895703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1354838562690634000195987306373351801561027077048500211110564705306292926653173436721554895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1354838562690634000195987306373351801561027077048500211110564705306292926653173436721554895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1354838562690634000195987306373351801561027077048500211110564705306292926653173436721554895703125 + (11030015432141103137186363700523382399578346983266088762798765206935053305465140402475222860768 : Int) * 3) * (1354838562690634000195987306373351801561027077048500211110564705306292926653173436721554895703125 : Int) = (462642869662352436535848799158307316253254039332766159132987000309032695523189619309660188095143 : Int) * 3 * 1354838562690634000195987306373351801561027077048500211110564705306292926653173436721554895703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082P08LogY ^ 2) * q11EdgeS001G005082P08LogH2)) = N3.frac (462642869662352436535848799158307316253254039332766159132987000309032695523189619309660188095143) (1354838562690634000195987306373351801561027077048500211110564705306292926653173436721554895703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1354838562690634000195987306373351801561027077048500211110564705306292926653173436721554895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1354838562690634000195987306373351801561027077048500211110564705306292926653173436721554895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (462642869662352436535848799158307316253254039332766159132987000309032695523189619309660188095143 : Int) * 1354838562690634000195987306373351801561027077048500211110564705306292926653173436721554895703125 = (462642869662352436535848799158307316253254039332766159132987000309032695523189619309660188095143 : Int) * 1354838562690634000195987306373351801561027077048500211110564705306292926653173436721554895703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082P08LogY ^ 2) * q11EdgeS001G005082P08LogH2)) = q11EdgeS001G005082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P08LogY ^ 2) 1 4 q11EdgeS001G005082P08LogH2 q11EdgeS001G005082P08LogH1 q11EdgeS001G005082P08LogH2_exact hBridge32
theorem q11EdgeS001G005082P08LogH0_exact : hsum (q11EdgeS001G005082P08LogY ^ 2) 0 6 = q11EdgeS001G005082P08LogH0 := by
  have hBridge1 : q11EdgeS001G005082P08LogY = N3.frac (-91197798253) (458558015635) := rfl
  have hInt2 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91197798253 : Int) * (-91197798253 : Int) * (210275453703108904453225 : Int) = (8317038406194889852009 : Int) * 458558015635 * 458558015635 := rfl
  have hBridge6 : (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) = N3.frac (8317038406194889852009) (210275453703108904453225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P08LogY ^ 2) = (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) := pow_two q11EdgeS001G005082P08LogY
  have hBridge8 : (q11EdgeS001G005082P08LogY ^ 2) = N3.frac (8317038406194889852009) (210275453703108904453225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P08LogH0 = N3.frac (288737111979575022640184837148869246682837287448933681782077066572043519829884531365416985228864102678274245252930520412) (284889293464241020772806990148305352122517022704700892382260661767116529852268110818701565455932709642410245730048828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P08LogH1 = N3.frac (462642869662352436535848799158307316253254039332766159132987000309032695523189619309660188095143) (1354838562690634000195987306373351801561027077048500211110564705306292926653173436721554895703125) := rfl
  have hInt19 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1354838562690634000195987306373351801561027077048500211110564705306292926653173436721554895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (284889293464241020772806990148305352122517022704700892382260661767116529852268110818701565455932709642410245730048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8317038406194889852009 : Int) * (462642869662352436535848799158307316253254039332766159132987000309032695523189619309660188095143 : Int) * (284889293464241020772806990148305352122517022704700892382260661767116529852268110818701565455932709642410245730048828125 : Int) = (3847818515334001867377847000563894560320264744232789399816404804926989977616420546715419772931393035863999522881692287 : Int) * 210275453703108904453225 * 1354838562690634000195987306373351801561027077048500211110564705306292926653173436721554895703125 := rfl
  have hBridge23 : ((q11EdgeS001G005082P08LogY ^ 2) * q11EdgeS001G005082P08LogH1) = N3.frac (3847818515334001867377847000563894560320264744232789399816404804926989977616420546715419772931393035863999522881692287) (284889293464241020772806990148305352122517022704700892382260661767116529852268110818701565455932709642410245730048828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (284889293464241020772806990148305352122517022704700892382260661767116529852268110818701565455932709642410245730048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (284889293464241020772806990148305352122517022704700892382260661767116529852268110818701565455932709642410245730048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 284889293464241020772806990148305352122517022704700892382260661767116529852268110818701565455932709642410245730048828125 + (3847818515334001867377847000563894560320264744232789399816404804926989977616420546715419772931393035863999522881692287 : Int) * 1) * (284889293464241020772806990148305352122517022704700892382260661767116529852268110818701565455932709642410245730048828125 : Int) = (288737111979575022640184837148869246682837287448933681782077066572043519829884531365416985228864102678274245252930520412 : Int) * 1 * 284889293464241020772806990148305352122517022704700892382260661767116529852268110818701565455932709642410245730048828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082P08LogY ^ 2) * q11EdgeS001G005082P08LogH1)) = N3.frac (288737111979575022640184837148869246682837287448933681782077066572043519829884531365416985228864102678274245252930520412) (284889293464241020772806990148305352122517022704700892382260661767116529852268110818701565455932709642410245730048828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (284889293464241020772806990148305352122517022704700892382260661767116529852268110818701565455932709642410245730048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (284889293464241020772806990148305352122517022704700892382260661767116529852268110818701565455932709642410245730048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (288737111979575022640184837148869246682837287448933681782077066572043519829884531365416985228864102678274245252930520412 : Int) * 284889293464241020772806990148305352122517022704700892382260661767116529852268110818701565455932709642410245730048828125 = (288737111979575022640184837148869246682837287448933681782077066572043519829884531365416985228864102678274245252930520412 : Int) * 284889293464241020772806990148305352122517022704700892382260661767116529852268110818701565455932709642410245730048828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082P08LogY ^ 2) * q11EdgeS001G005082P08LogH1)) = q11EdgeS001G005082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P08LogY ^ 2) 0 5 q11EdgeS001G005082P08LogH1 q11EdgeS001G005082P08LogH0 q11EdgeS001G005082P08LogH1_exact hBridge32
theorem q11EdgeS001G005082P08LogP0_exact : (q11EdgeS001G005082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G005082P08LogP0 := by
  have hBridge1 : q11EdgeS001G005082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G005082P08LogP1_exact : (q11EdgeS001G005082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G005082P08LogP1 := by
  have hBridge1 : q11EdgeS001G005082P08LogP1 = N3.frac (8317038406194889852009) (210275453703108904453225) := rfl
  have hBridge2 : q11EdgeS001G005082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082P08LogY = N3.frac (-91197798253) (458558015635) := rfl
  have hInt4 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91197798253 : Int) * (-91197798253 : Int) * (210275453703108904453225 : Int) = (8317038406194889852009 : Int) * 458558015635 * 458558015635 := rfl
  have hBridge8 : (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) = N3.frac (8317038406194889852009) (210275453703108904453225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P08LogY ^ 2) = (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) := pow_two q11EdgeS001G005082P08LogY
  have hBridge10 : (q11EdgeS001G005082P08LogY ^ 2) = N3.frac (8317038406194889852009) (210275453703108904453225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8317038406194889852009 : Int) * (210275453703108904453225 : Int) = (8317038406194889852009 : Int) * 1 * 210275453703108904453225 := rfl
  have hBridge15 : (q11EdgeS001G005082P08LogP0 * (q11EdgeS001G005082P08LogY ^ 2)) = N3.frac (8317038406194889852009) (210275453703108904453225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8317038406194889852009 : Int) * 210275453703108904453225 = (8317038406194889852009 : Int) * 210275453703108904453225 := rfl
  have hBridge19 : (q11EdgeS001G005082P08LogP0 * (q11EdgeS001G005082P08LogY ^ 2)) = q11EdgeS001G005082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P08LogY ^ 2) 0 q11EdgeS001G005082P08LogP0 q11EdgeS001G005082P08LogP1 q11EdgeS001G005082P08LogP0_exact hBridge19
theorem q11EdgeS001G005082P08LogP2_exact : (q11EdgeS001G005082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G005082P08LogP2 := by
  have hBridge1 : q11EdgeS001G005082P08LogP2 = N3.frac (69173127850120833604235000569724089921336081) (44215766430048296278833339893264282236212900625) := rfl
  have hBridge2 : q11EdgeS001G005082P08LogP1 = N3.frac (8317038406194889852009) (210275453703108904453225) := rfl
  have hBridge3 : q11EdgeS001G005082P08LogY = N3.frac (-91197798253) (458558015635) := rfl
  have hInt4 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91197798253 : Int) * (-91197798253 : Int) * (210275453703108904453225 : Int) = (8317038406194889852009 : Int) * 458558015635 * 458558015635 := rfl
  have hBridge8 : (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) = N3.frac (8317038406194889852009) (210275453703108904453225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P08LogY ^ 2) = (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) := pow_two q11EdgeS001G005082P08LogY
  have hBridge10 : (q11EdgeS001G005082P08LogY ^ 2) = N3.frac (8317038406194889852009) (210275453703108904453225) := hBridge9.trans hBridge8
  have hInt11 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44215766430048296278833339893264282236212900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8317038406194889852009 : Int) * (8317038406194889852009 : Int) * (44215766430048296278833339893264282236212900625 : Int) = (69173127850120833604235000569724089921336081 : Int) * 210275453703108904453225 * 210275453703108904453225 := rfl
  have hBridge15 : (q11EdgeS001G005082P08LogP1 * (q11EdgeS001G005082P08LogY ^ 2)) = N3.frac (69173127850120833604235000569724089921336081) (44215766430048296278833339893264282236212900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44215766430048296278833339893264282236212900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44215766430048296278833339893264282236212900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69173127850120833604235000569724089921336081 : Int) * 44215766430048296278833339893264282236212900625 = (69173127850120833604235000569724089921336081 : Int) * 44215766430048296278833339893264282236212900625 := rfl
  have hBridge19 : (q11EdgeS001G005082P08LogP1 * (q11EdgeS001G005082P08LogY ^ 2)) = q11EdgeS001G005082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P08LogY ^ 2) 1 q11EdgeS001G005082P08LogP1 q11EdgeS001G005082P08LogP2 q11EdgeS001G005082P08LogP1_exact hBridge19
theorem q11EdgeS001G005082P08LogP3_exact : (q11EdgeS001G005082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G005082P08LogP3 := by
  have hBridge1 : q11EdgeS001G005082P08LogP3 = N3.frac (575315561006084325476867589581724210035841263081258283277642036729) (9297490346909097406100835861495545687926287621940884110612256885765625) := rfl
  have hBridge2 : q11EdgeS001G005082P08LogP2 = N3.frac (69173127850120833604235000569724089921336081) (44215766430048296278833339893264282236212900625) := rfl
  have hBridge3 : q11EdgeS001G005082P08LogY = N3.frac (-91197798253) (458558015635) := rfl
  have hInt4 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91197798253 : Int) * (-91197798253 : Int) * (210275453703108904453225 : Int) = (8317038406194889852009 : Int) * 458558015635 * 458558015635 := rfl
  have hBridge8 : (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) = N3.frac (8317038406194889852009) (210275453703108904453225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P08LogY ^ 2) = (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) := pow_two q11EdgeS001G005082P08LogY
  have hBridge10 : (q11EdgeS001G005082P08LogY ^ 2) = N3.frac (8317038406194889852009) (210275453703108904453225) := hBridge9.trans hBridge8
  have hInt11 : (44215766430048296278833339893264282236212900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9297490346909097406100835861495545687926287621940884110612256885765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69173127850120833604235000569724089921336081 : Int) * (8317038406194889852009 : Int) * (9297490346909097406100835861495545687926287621940884110612256885765625 : Int) = (575315561006084325476867589581724210035841263081258283277642036729 : Int) * 44215766430048296278833339893264282236212900625 * 210275453703108904453225 := rfl
  have hBridge15 : (q11EdgeS001G005082P08LogP2 * (q11EdgeS001G005082P08LogY ^ 2)) = N3.frac (575315561006084325476867589581724210035841263081258283277642036729) (9297490346909097406100835861495545687926287621940884110612256885765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9297490346909097406100835861495545687926287621940884110612256885765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9297490346909097406100835861495545687926287621940884110612256885765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (575315561006084325476867589581724210035841263081258283277642036729 : Int) * 9297490346909097406100835861495545687926287621940884110612256885765625 = (575315561006084325476867589581724210035841263081258283277642036729 : Int) * 9297490346909097406100835861495545687926287621940884110612256885765625 := rfl
  have hBridge19 : (q11EdgeS001G005082P08LogP2 * (q11EdgeS001G005082P08LogY ^ 2)) = q11EdgeS001G005082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P08LogY ^ 2) 2 q11EdgeS001G005082P08LogP2 q11EdgeS001G005082P08LogP3 q11EdgeS001G005082P08LogP2_exact hBridge19
theorem q11EdgeS001G005082P08LogP4_exact : (q11EdgeS001G005082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G005082P08LogP4 := by
  have hBridge1 : q11EdgeS001G005082P08LogP4 = N3.frac (4784921616569162499208662592468607043454573203071312577173498442764640669970592152438561) (1955034000996585858868668551765298414950977023158008962641507511264491957652486921676125390625) := rfl
  have hBridge2 : q11EdgeS001G005082P08LogP3 = N3.frac (575315561006084325476867589581724210035841263081258283277642036729) (9297490346909097406100835861495545687926287621940884110612256885765625) := rfl
  have hBridge3 : q11EdgeS001G005082P08LogY = N3.frac (-91197798253) (458558015635) := rfl
  have hInt4 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91197798253 : Int) * (-91197798253 : Int) * (210275453703108904453225 : Int) = (8317038406194889852009 : Int) * 458558015635 * 458558015635 := rfl
  have hBridge8 : (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) = N3.frac (8317038406194889852009) (210275453703108904453225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P08LogY ^ 2) = (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) := pow_two q11EdgeS001G005082P08LogY
  have hBridge10 : (q11EdgeS001G005082P08LogY ^ 2) = N3.frac (8317038406194889852009) (210275453703108904453225) := hBridge9.trans hBridge8
  have hInt11 : (9297490346909097406100835861495545687926287621940884110612256885765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1955034000996585858868668551765298414950977023158008962641507511264491957652486921676125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (575315561006084325476867589581724210035841263081258283277642036729 : Int) * (8317038406194889852009 : Int) * (1955034000996585858868668551765298414950977023158008962641507511264491957652486921676125390625 : Int) = (4784921616569162499208662592468607043454573203071312577173498442764640669970592152438561 : Int) * 9297490346909097406100835861495545687926287621940884110612256885765625 * 210275453703108904453225 := rfl
  have hBridge15 : (q11EdgeS001G005082P08LogP3 * (q11EdgeS001G005082P08LogY ^ 2)) = N3.frac (4784921616569162499208662592468607043454573203071312577173498442764640669970592152438561) (1955034000996585858868668551765298414950977023158008962641507511264491957652486921676125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1955034000996585858868668551765298414950977023158008962641507511264491957652486921676125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1955034000996585858868668551765298414950977023158008962641507511264491957652486921676125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4784921616569162499208662592468607043454573203071312577173498442764640669970592152438561 : Int) * 1955034000996585858868668551765298414950977023158008962641507511264491957652486921676125390625 = (4784921616569162499208662592468607043454573203071312577173498442764640669970592152438561 : Int) * 1955034000996585858868668551765298414950977023158008962641507511264491957652486921676125390625 := rfl
  have hBridge19 : (q11EdgeS001G005082P08LogP3 * (q11EdgeS001G005082P08LogY ^ 2)) = q11EdgeS001G005082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P08LogY ^ 2) 3 q11EdgeS001G005082P08LogP3 q11EdgeS001G005082P08LogP4 q11EdgeS001G005082P08LogP3_exact hBridge19
theorem q11EdgeS001G005082P08LogP5_exact : (q11EdgeS001G005082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G005082P08LogP5 := by
  have hBridge1 : q11EdgeS001G005082P08LogP5 = N3.frac (39796376855637863126901220511240779961990817350959780664843650686293432773962178599382349707344613921754919049) (411095661564561357536518023302027925140717204480087867795469930399879552456375340286726645679556579570577555166015625) := rfl
  have hBridge2 : q11EdgeS001G005082P08LogP4 = N3.frac (4784921616569162499208662592468607043454573203071312577173498442764640669970592152438561) (1955034000996585858868668551765298414950977023158008962641507511264491957652486921676125390625) := rfl
  have hBridge3 : q11EdgeS001G005082P08LogY = N3.frac (-91197798253) (458558015635) := rfl
  have hInt4 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91197798253 : Int) * (-91197798253 : Int) * (210275453703108904453225 : Int) = (8317038406194889852009 : Int) * 458558015635 * 458558015635 := rfl
  have hBridge8 : (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) = N3.frac (8317038406194889852009) (210275453703108904453225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P08LogY ^ 2) = (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) := pow_two q11EdgeS001G005082P08LogY
  have hBridge10 : (q11EdgeS001G005082P08LogY ^ 2) = N3.frac (8317038406194889852009) (210275453703108904453225) := hBridge9.trans hBridge8
  have hInt11 : (1955034000996585858868668551765298414950977023158008962641507511264491957652486921676125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (411095661564561357536518023302027925140717204480087867795469930399879552456375340286726645679556579570577555166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4784921616569162499208662592468607043454573203071312577173498442764640669970592152438561 : Int) * (8317038406194889852009 : Int) * (411095661564561357536518023302027925140717204480087867795469930399879552456375340286726645679556579570577555166015625 : Int) = (39796376855637863126901220511240779961990817350959780664843650686293432773962178599382349707344613921754919049 : Int) * 1955034000996585858868668551765298414950977023158008962641507511264491957652486921676125390625 * 210275453703108904453225 := rfl
  have hBridge15 : (q11EdgeS001G005082P08LogP4 * (q11EdgeS001G005082P08LogY ^ 2)) = N3.frac (39796376855637863126901220511240779961990817350959780664843650686293432773962178599382349707344613921754919049) (411095661564561357536518023302027925140717204480087867795469930399879552456375340286726645679556579570577555166015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (411095661564561357536518023302027925140717204480087867795469930399879552456375340286726645679556579570577555166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (411095661564561357536518023302027925140717204480087867795469930399879552456375340286726645679556579570577555166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39796376855637863126901220511240779961990817350959780664843650686293432773962178599382349707344613921754919049 : Int) * 411095661564561357536518023302027925140717204480087867795469930399879552456375340286726645679556579570577555166015625 = (39796376855637863126901220511240779961990817350959780664843650686293432773962178599382349707344613921754919049 : Int) * 411095661564561357536518023302027925140717204480087867795469930399879552456375340286726645679556579570577555166015625 := rfl
  have hBridge19 : (q11EdgeS001G005082P08LogP4 * (q11EdgeS001G005082P08LogY ^ 2)) = q11EdgeS001G005082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P08LogY ^ 2) 4 q11EdgeS001G005082P08LogP4 q11EdgeS001G005082P08LogP5 q11EdgeS001G005082P08LogP4_exact hBridge19
theorem q11EdgeS001G005082P08LogP6_exact : (q11EdgeS001G005082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G005082P08LogP6 := by
  have hBridge1 : q11EdgeS001G005082P08LogP6 = N3.frac (330987994735745535250098358662363298509470039055021799789386357811033216877997574600560369730304867297749016917528053173027385019441) (86443326750867848430418783943350126387238095451089431668336576512570726848219040481918578791107383801134786740141031987604921580742431640625) := rfl
  have hBridge2 : q11EdgeS001G005082P08LogP5 = N3.frac (39796376855637863126901220511240779961990817350959780664843650686293432773962178599382349707344613921754919049) (411095661564561357536518023302027925140717204480087867795469930399879552456375340286726645679556579570577555166015625) := rfl
  have hBridge3 : q11EdgeS001G005082P08LogY = N3.frac (-91197798253) (458558015635) := rfl
  have hInt4 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91197798253 : Int) * (-91197798253 : Int) * (210275453703108904453225 : Int) = (8317038406194889852009 : Int) * 458558015635 * 458558015635 := rfl
  have hBridge8 : (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) = N3.frac (8317038406194889852009) (210275453703108904453225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P08LogY ^ 2) = (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) := pow_two q11EdgeS001G005082P08LogY
  have hBridge10 : (q11EdgeS001G005082P08LogY ^ 2) = N3.frac (8317038406194889852009) (210275453703108904453225) := hBridge9.trans hBridge8
  have hInt11 : (411095661564561357536518023302027925140717204480087867795469930399879552456375340286726645679556579570577555166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86443326750867848430418783943350126387238095451089431668336576512570726848219040481918578791107383801134786740141031987604921580742431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39796376855637863126901220511240779961990817350959780664843650686293432773962178599382349707344613921754919049 : Int) * (8317038406194889852009 : Int) * (86443326750867848430418783943350126387238095451089431668336576512570726848219040481918578791107383801134786740141031987604921580742431640625 : Int) = (330987994735745535250098358662363298509470039055021799789386357811033216877997574600560369730304867297749016917528053173027385019441 : Int) * 411095661564561357536518023302027925140717204480087867795469930399879552456375340286726645679556579570577555166015625 * 210275453703108904453225 := rfl
  have hBridge15 : (q11EdgeS001G005082P08LogP5 * (q11EdgeS001G005082P08LogY ^ 2)) = N3.frac (330987994735745535250098358662363298509470039055021799789386357811033216877997574600560369730304867297749016917528053173027385019441) (86443326750867848430418783943350126387238095451089431668336576512570726848219040481918578791107383801134786740141031987604921580742431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86443326750867848430418783943350126387238095451089431668336576512570726848219040481918578791107383801134786740141031987604921580742431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (86443326750867848430418783943350126387238095451089431668336576512570726848219040481918578791107383801134786740141031987604921580742431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (330987994735745535250098358662363298509470039055021799789386357811033216877997574600560369730304867297749016917528053173027385019441 : Int) * 86443326750867848430418783943350126387238095451089431668336576512570726848219040481918578791107383801134786740141031987604921580742431640625 = (330987994735745535250098358662363298509470039055021799789386357811033216877997574600560369730304867297749016917528053173027385019441 : Int) * 86443326750867848430418783943350126387238095451089431668336576512570726848219040481918578791107383801134786740141031987604921580742431640625 := rfl
  have hBridge19 : (q11EdgeS001G005082P08LogP5 * (q11EdgeS001G005082P08LogY ^ 2)) = q11EdgeS001G005082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P08LogY ^ 2) 5 q11EdgeS001G005082P08LogP5 q11EdgeS001G005082P08LogP6 q11EdgeS001G005082P08LogP5_exact hBridge19
def q11EdgeS001G005082P08LogPositive : QI := ⟨((318875809909 : Rat) / 1099511627776), ((159437906699 : Rat) / 549755813888)⟩
theorem q11EdgeS001G005082P08LogPositive_exact : logPos q11EdgeS001G005082P08LogArgument q11EdgeS001G005082P08LogK = q11EdgeS001G005082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G005082P08LogArgument q11EdgeS001G005082P08LogK q11EdgeS001G005082P08LogDown q11EdgeS001G005082P08LogUp q11EdgeS001G005082P08LogY q11EdgeS001G005082P08LogH0 q11EdgeS001G005082P08LogP6 q11EdgeS001G005082P08LogPositive
    q11EdgeS001G005082P08LogDown_exact q11EdgeS001G005082P08LogUp_exact q11EdgeS001G005082P08LogY_exact q11EdgeS001G005082P08LogH0_exact q11EdgeS001G005082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P08LogDown = N3.frac (183680108691) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G005082P08LogUp = N3.frac (734720434765) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G005082P08LogY = N3.frac (-91197798253) (458558015635) := rfl
  have hBridge7 : q11EdgeS001G005082P08LogH0 = N3.frac (288737111979575022640184837148869246682837287448933681782077066572043519829884531365416985228864102678274245252930520412) (284889293464241020772806990148305352122517022704700892382260661767116529852268110818701565455932709642410245730048828125) := rfl
  have hBridge8 : q11EdgeS001G005082P08LogP6 = N3.frac (330987994735745535250098358662363298509470039055021799789386357811033216877997574600560369730304867297749016917528053173027385019441) (86443326750867848430418783943350126387238095451089431668336576512570726848219040481918578791107383801134786740141031987604921580742431640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (183680108691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183680108690 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G005082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (458558015635 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458558015634 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-91197798253 : Int) * 1 < (0 : Int) * 458558015635 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91197798252 rfl
  have hBridge16 : q11EdgeS001G005082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G005082P08LogY) = N3.frac (91197798253) (458558015635) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-91197798253) (458558015635))
  have hInt18 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (284889293464241020772806990148305352122517022704700892382260661767116529852268110818701565455932709642410245730048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130638269086619537316945187571263896627351341332975881797023136935250868424863304601014065102740567371712272720563922516657177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-91197798253 : Int) * (288737111979575022640184837148869246682837287448933681782077066572043519829884531365416985228864102678274245252930520412 : Int) * (130638269086619537316945187571263896627351341332975881797023136935250868424863304601014065102740567371712272720563922516657177734375 : Int) = (-26332188886467152371417484188932237286057484418393622951138365828535275211381814371748748840121429468407131584782600557559874440236 : Int) * 458558015635 * 284889293464241020772806990148305352122517022704700892382260661767116529852268110818701565455932709642410245730048828125 := rfl
  have hBridge22 : (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogH0) = N3.frac (-26332188886467152371417484188932237286057484418393622951138365828535275211381814371748748840121429468407131584782600557559874440236) (130638269086619537316945187571263896627351341332975881797023136935250868424863304601014065102740567371712272720563922516657177734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (130638269086619537316945187571263896627351341332975881797023136935250868424863304601014065102740567371712272720563922516657177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130638269086619537316945187571263896627351341332975881797023136935250868424863304601014065102740567371712272720563922516657177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-26332188886467152371417484188932237286057484418393622951138365828535275211381814371748748840121429468407131584782600557559874440236 : Int) * (130638269086619537316945187571263896627351341332975881797023136935250868424863304601014065102740567371712272720563922516657177734375 : Int) = (-52664377772934304742834968377864474572114968836787245902276731657070550422763628743497497680242858936814263169565201115119748880472 : Int) * 1 * 130638269086619537316945187571263896627351341332975881797023136935250868424863304601014065102740567371712272720563922516657177734375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogH0)) = N3.frac (-52664377772934304742834968377864474572114968836787245902276731657070550422763628743497497680242858936814263169565201115119748880472) (130638269086619537316945187571263896627351341332975881797023136935250868424863304601014065102740567371712272720563922516657177734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (86443326750867848430418783943350126387238095451089431668336576512570726848219040481918578791107383801134786740141031987604921580742431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39639280379765872590374786937092434210158352638328289984752347986893781136108941037212317588089599100044711268727982028277172756425036883169637451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91197798253 : Int) * (330987994735745535250098358662363298509470039055021799789386357811033216877997574600560369730304867297749016917528053173027385019441 : Int) * (39639280379765872590374786937092434210158352638328289984752347986893781136108941037212317588089599100044711268727982028277172756425036883169637451171875 : Int) = (30185376368075547371283970011696643041658264231687908863709414950321078010321217323045221659411431308004052125873807332741607960247134800836573 : Int) * 458558015635 * 86443326750867848430418783943350126387238095451089431668336576512570726848219040481918578791107383801134786740141031987604921580742431640625 := rfl
  have hBridge32 : ((-q11EdgeS001G005082P08LogY) * q11EdgeS001G005082P08LogP6) = N3.frac (30185376368075547371283970011696643041658264231687908863709414950321078010321217323045221659411431308004052125873807332741607960247134800836573) (39639280379765872590374786937092434210158352638328289984752347986893781136108941037212317588089599100044711268727982028277172756425036883169637451171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (458558015635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-91197798253 : Int) * (-91197798253 : Int) * (210275453703108904453225 : Int) = (8317038406194889852009 : Int) * 458558015635 * 458558015635 := rfl
  have hBridge37 : (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) = N3.frac (8317038406194889852009) (210275453703108904453225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G005082P08LogY ^ 2) = (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogY) := pow_two q11EdgeS001G005082P08LogY
  have hBridge39 : (q11EdgeS001G005082P08LogY ^ 2) = N3.frac (8317038406194889852009) (210275453703108904453225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 210275453703108904453225 - (8317038406194889852009 : Int) * 1) * (210275453703108904453225 : Int) = (201958415296914014601216 : Int) * 1 * 210275453703108904453225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G005082P08LogY ^ 2)) = N3.frac (201958415296914014601216) (210275453703108904453225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (39639280379765872590374786937092434210158352638328289984752347986893781136108941037212317588089599100044711268727982028277172756425036883169637451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (210275453703108904453225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (38071425399517333909993854006563050096529747525952005972758713007447797407294365549146919570231844475767709752488631453280800934458715380121600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (201958415296914014601216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (30185376368075547371283970011696643041658264231687908863709414950321078010321217323045221659411431308004052125873807332741607960247134800836573 : Int) * 210275453703108904453225 * (38071425399517333909993854006563050096529747525952005972758713007447797407294365549146919570231844475767709752488631453280800934458715380121600000000000 : Int) = (30185376368075547371283970011696643041658264231687908863709414950321078010321217323045221659411431308004052125873807332741607960247134800836573 : Int) * 39639280379765872590374786937092434210158352638328289984752347986893781136108941037212317588089599100044711268727982028277172756425036883169637451171875 * (201958415296914014601216 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G005082P08LogY) * q11EdgeS001G005082P08LogP6) / ((1 : Rat) - (q11EdgeS001G005082P08LogY ^ 2))) = N3.frac (30185376368075547371283970011696643041658264231687908863709414950321078010321217323045221659411431308004052125873807332741607960247134800836573) (38071425399517333909993854006563050096529747525952005972758713007447797407294365549146919570231844475767709752488631453280800934458715380121600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38071425399517333909993854006563050096529747525952005972758713007447797407294365549146919570231844475767709752488631453280800934458715380121600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (19035712699758666954996927003281525048264873762976002986379356503723898703647182774573459785115922237883854876244315726640400467229357690060800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (30185376368075547371283970011696643041658264231687908863709414950321078010321217323045221659411431308004052125873807332741607960247134800836573 : Int) * (19035712699758666954996927003281525048264873762976002986379356503723898703647182774573459785115922237883854876244315726640400467229357690060800000000000 : Int) = (30185376368075547371283970011696643041658264231687908863709414950321078010321217323045221659411431308004052125873807332741607960247134800836573 : Int) * 1 * 38071425399517333909993854006563050096529747525952005972758713007447797407294365549146919570231844475767709752488631453280800934458715380121600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G005082P08LogY) * q11EdgeS001G005082P08LogP6) / ((1 : Rat) - (q11EdgeS001G005082P08LogY ^ 2)))) = N3.frac (30185376368075547371283970011696643041658264231687908863709414950321078010321217323045221659411431308004052125873807332741607960247134800836573) (19035712699758666954996927003281525048264873762976002986379356503723898703647182774573459785115922237883854876244315726640400467229357690060800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G005082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G005082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G005082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G005082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734720434765 : Int) * 274877906944 - (183680108691 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G005082P08LogUp - q11EdgeS001G005082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734720434764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (183680108691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (734720434764 : Int) = (1 : Int) * 1099511627776 * (183680108691 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G005082P08LogUp - q11EdgeS001G005082P08LogDown) / q11EdgeS001G005082P08LogDown) = N3.frac (1) (734720434764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (130638269086619537316945187571263896627351341332975881797023136935250868424863304601014065102740567371712272720563922516657177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19035712699758666954996927003281525048264873762976002986379356503723898703647182774573459785115922237883854876244315726640400467229357690060800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (879449926728850413320858027551606457229837167849491337970726270472044120108499844185293842072355607390234095282487386570786501585996325280808960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-52664377772934304742834968377864474572114968836787245902276731657070550422763628743497497680242858936814263169565201115119748880472 : Int) * 19035712699758666954996927003281525048264873762976002986379356503723898703647182774573459785115922237883854876244315726640400467229357690060800000000000 - (30185376368075547371283970011696643041658264231687908863709414950321078010321217323045221659411431308004052125873807332741607960247134800836573 : Int) * 130638269086619537316945187571263896627351341332975881797023136935250868424863304601014065102740567371712272720563922516657177734375) * (879449926728850413320858027551606457229837167849491337970726270472044120108499844185293842072355607390234095282487386570786501585996325280808960000000000 : Int) = (-354533810648558852072653766779835065550225593375468530364086015032381933172961087004662580803952602657967494636735547717020150861293696306110383716311471 : Int) * 130638269086619537316945187571263896627351341332975881797023136935250868424863304601014065102740567371712272720563922516657177734375 * 19035712699758666954996927003281525048264873762976002986379356503723898703647182774573459785115922237883854876244315726640400467229357690060800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082P08LogY) * q11EdgeS001G005082P08LogP6) / ((1 : Rat) - (q11EdgeS001G005082P08LogY ^ 2))))) = N3.frac (-354533810648558852072653766779835065550225593375468530364086015032381933172961087004662580803952602657967494636735547717020150861293696306110383716311471) (879449926728850413320858027551606457229837167849491337970726270472044120108499844185293842072355607390234095282487386570786501585996325280808960000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G005082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (879449926728850413320858027551606457229837167849491337970726270472044120108499844185293842072355607390234095282487386570786501585996325280808960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (42941890953557149087932520876543284044425642961400944236851868675392779302172843954360050882439238642101274183715204422401684647753726820352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-354533810648558852072653766779835065550225593375468530364086015032381933172961087004662580803952602657967494636735547717020150861293696306110383716311471 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 879449926728850413320858027551606457229837167849491337970726270472044120108499844185293842072355607390234095282487386570786501585996325280808960000000000) * (42941890953557149087932520876543284044425642961400944236851868675392779302172843954360050882439238642101274183715204422401684647753726820352000000000000000000000 : Int) = (12453829419296596577220582692655246166295861328494599834998057305825798824389943823507944343940268127052261773942943848491496229974800891419078545898871167932909 : Int) * 879449926728850413320858027551606457229837167849491337970726270472044120108499844185293842072355607390234095282487386570786501585996325280808960000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082P08LogY) * q11EdgeS001G005082P08LogP6) / ((1 : Rat) - (q11EdgeS001G005082P08LogY ^ 2))))) + ((q11EdgeS001G005082P08LogK : Rat) * L2.lo)) = N3.frac (12453829419296596577220582692655246166295861328494599834998057305825798824389943823507944343940268127052261773942943848491496229974800891419078545898871167932909) (42941890953557149087932520876543284044425642961400944236851868675392779302172843954360050882439238642101274183715204422401684647753726820352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (130638269086619537316945187571263896627351341332975881797023136935250868424863304601014065102740567371712272720563922516657177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19035712699758666954996927003281525048264873762976002986379356503723898703647182774573459785115922237883854876244315726640400467229357690060800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4397249633644252066604290137758032286149185839247456689853631352360220600542499220926469210361778036951170476412436932853932507929981626404044800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-52664377772934304742834968377864474572114968836787245902276731657070550422763628743497497680242858936814263169565201115119748880472 : Int) * 19035712699758666954996927003281525048264873762976002986379356503723898703647182774573459785115922237883854876244315726640400467229357690060800000000000 + (30185376368075547371283970011696643041658264231687908863709414950321078010321217323045221659411431308004052125873807332741607960247134800836573 : Int) * 130638269086619537316945187571263896627351341332975881797023136935250868424863304601014065102740567371712272720563922516657177734375) * (4397249633644252066604290137758032286149185839247456689853631352360220600542499220926469210361778036951170476412436932853932507929981626404044800000000000 : Int) = (-1772669039297150378312365948365981182347278881631224576780616180128159958816467394254910500772870606641756208885805656431401766579845603896375640595060629 : Int) * 130638269086619537316945187571263896627351341332975881797023136935250868424863304601014065102740567371712272720563922516657177734375 * 19035712699758666954996927003281525048264873762976002986379356503723898703647182774573459785115922237883854876244315726640400467229357690060800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P08LogY) * q11EdgeS001G005082P08LogP6) / ((1 : Rat) - (q11EdgeS001G005082P08LogY ^ 2))))) = N3.frac (-1772669039297150378312365948365981182347278881631224576780616180128159958816467394254910500772870606641756208885805656431401766579845603896375640595060629) (4397249633644252066604290137758032286149185839247456689853631352360220600542499220926469210361778036951170476412436932853932507929981626404044800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4397249633644252066604290137758032286149185839247456689853631352360220600542499220926469210361778036951170476412436932853932507929981626404044800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734720434764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4397249633644252066604290137758032286149185839247456689853631352360220600542499220926469210361778036951170476412436932853932507929981626404044800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1772669039297150378312365948365981182347278881631224576780616180128159958816467394254910500772870606641756208885805656431401766579845603896375640595060629 : Int) * 734720434764 + (1 : Int) * 4397249633644252066604290137758032286149185839247456689853631352360220600542499220926469210361778036951170476412436932853932507929981626404044800000000000) * (4397249633644252066604290137758032286149185839247456689853631352360220600542499220926469210361778036951170476412436932853932507929981626404044800000000000 : Int) = (-1772669039291165449316813108856957916563351797840291257205929625902293547261350251327546373556530961435865162306243108304930779978389384231172440595060629 : Int) * 4397249633644252066604290137758032286149185839247456689853631352360220600542499220926469210361778036951170476412436932853932507929981626404044800000000000 * 734720434764 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P08LogY) * q11EdgeS001G005082P08LogP6) / ((1 : Rat) - (q11EdgeS001G005082P08LogY ^ 2))))) + ((q11EdgeS001G005082P08LogUp - q11EdgeS001G005082P08LogDown) / q11EdgeS001G005082P08LogDown)) = N3.frac (-1772669039291165449316813108856957916563351797840291257205929625902293547261350251327546373556530961435865162306243108304930779978389384231172440595060629) (4397249633644252066604290137758032286149185839247456689853631352360220600542499220926469210361778036951170476412436932853932507929981626404044800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G005082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4397249633644252066604290137758032286149185839247456689853631352360220600542499220926469210361778036951170476412436932853932507929981626404044800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (42941890953557149087932520876543284044425642961400944236851868675392779302172843954360050882439238642101274183715204422401684647753726820352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1772669039291165449316813108856957916563351797840291257205929625902293547261350251327546373556530961435865162306243108304930779978389384231172440595060629 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4397249633644252066604290137758032286149185839247456689853631352360220600542499220926469210361778036951170476412436932853932507929981626404044800000000000) * (42941890953557149087932520876543284044425642961400944236851868675392779302172843954360050882439238642101274183715204422401684647753726820352000000000000000000000 : Int) = (12453829555542971685139068773474207721514420500123598144574713898588138426863662720462307147297441477393070173237830648463382409706163530405732945258506984597011 : Int) * 4397249633644252066604290137758032286149185839247456689853631352360220600542499220926469210361778036951170476412436932853932507929981626404044800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P08LogY) * q11EdgeS001G005082P08LogP6) / ((1 : Rat) - (q11EdgeS001G005082P08LogY ^ 2))))) + ((q11EdgeS001G005082P08LogUp - q11EdgeS001G005082P08LogDown) / q11EdgeS001G005082P08LogDown)) + ((q11EdgeS001G005082P08LogK : Rat) * L2.hi)) = N3.frac (12453829555542971685139068773474207721514420500123598144574713898588138426863662720462307147297441477393070173237830648463382409706163530405732945258506984597011) (42941890953557149087932520876543284044425642961400944236851868675392779302172843954360050882439238642101274183715204422401684647753726820352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (42941890953557149087932520876543284044425642961400944236851868675392779302172843954360050882439238642101274183715204422401684647753726820352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318875809909 : Int) * 42941890953557149087932520876543284044425642961400944236851868675392779302172843954360050882439238642101274183715204422401684647753726820352000000000000000000000 ≤ (12453829419296596577220582692655246166295861328494599834998057305825798824389943823507944343940268127052261773942943848491496229974800891419078545898871167932909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15941507625049705364792531929082041660275997400969453800273594629636844097981683141114242607749932757408863813415206934879554172807538115298966934827027748880384 rfl
  have hInt115 : (12453829419296596577220582692655246166295861328494599834998057305825798824389943823507944343940268127052261773942943848491496229974800891419078545898871167932909 : Int) * 1099511627776 < ((318875809909 : Int)+1) * 42941890953557149087932520876543284044425642961400944236851868675392779302172843954360050882439238642101274183715204422401684647753726820352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27000383328507443723139988947461242384149645560431490436578274045755935204191160813245808274689305884692410370299997487522130474946188705053033065172972251119615 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082P08LogY) * q11EdgeS001G005082P08LogP6) / ((1 : Rat) - (q11EdgeS001G005082P08LogY ^ 2))))) + ((q11EdgeS001G005082P08LogK : Rat) * L2.lo))) = N3.frac (318875809909) 1099511627776 := root129_rdn_cert (318875809909 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (42941890953557149087932520876543284044425642961400944236851868675392779302172843954360050882439238642101274183715204422401684647753726820352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318875813398 : Int)-1) * 42941890953557149087932520876543284044425642961400944236851868675392779302172843954360050882439238642101274183715204422401684647753726820352000000000000000000000 < (12453829555542971685139068773474207721514420500123598144574713898588138426863662720462307147297441477393070173237830648463382409706163530405732945258506984597011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39099535104655984499014825290429796946807436961458015420837611485610058769644625037369032619115316576618467085526466111232136398575806507787715745724923994177535 rfl
  have hInt119 : (12453829555542971685139068773474207721514420500123598144574713898588138426863662720462307147297441477393070173237830648463382409706163530405732945258506984597011 : Int) * 1099511627776 ≤ (318875813398 : Int) * 42941890953557149087932520876543284044425642961400944236851868675392779302172843954360050882439238642101274183715204422401684647753726820352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3842355848901164588917695586113487097618205999942928816014257189782720532528218916991018263323922065482807098188738311169548249177920312564284254275076005822464 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P08LogY) * q11EdgeS001G005082P08LogP6) / ((1 : Rat) - (q11EdgeS001G005082P08LogY ^ 2))))) + ((q11EdgeS001G005082P08LogUp - q11EdgeS001G005082P08LogDown) / q11EdgeS001G005082P08LogDown)) + ((q11EdgeS001G005082P08LogK : Rat) * L2.hi))) = N3.frac (318875813398) 1099511627776 := root129_rup_cert (318875813398 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G005082P08LogPositive.lo = N3.frac (318875809909) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G005082P08LogPositive.hi = N3.frac (159437906699) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318875809909 : Int) * 1099511627776 = (318875809909 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082P08LogY) * q11EdgeS001G005082P08LogP6) / ((1 : Rat) - (q11EdgeS001G005082P08LogY ^ 2))))) + ((q11EdgeS001G005082P08LogK : Rat) * L2.lo))) = q11EdgeS001G005082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318875813398 : Int) * 549755813888 = (159437906699 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G005082P08LogY * q11EdgeS001G005082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P08LogY) * q11EdgeS001G005082P08LogP6) / ((1 : Rat) - (q11EdgeS001G005082P08LogY ^ 2))))) + ((q11EdgeS001G005082P08LogUp - q11EdgeS001G005082P08LogDown) / q11EdgeS001G005082P08LogDown)) + ((q11EdgeS001G005082P08LogK : Rat) * L2.hi))) = q11EdgeS001G005082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G005082P08LogValue : QI := ⟨((318875809909 : Rat) / 1099511627776), ((159437906699 : Rat) / 549755813888)⟩
theorem q11EdgeS001G005082P08LogValue_exact : logI q11EdgeS001G005082P08LogArgument = q11EdgeS001G005082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G005082P08LogArgument q11EdgeS001G005082P08LogK q11EdgeS001G005082P08LogPositive q11EdgeS001G005082P08LogValue q11EdgeS001G005082P08LogK_exact q11EdgeS001G005082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P08LogArgument = N3.frac (33492714250882001301368245988171948845154561) (25060980355371287241296828628707514025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25060980355371287241296828628707514025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25060980355371287241296828628707514024999999 rfl
  have hInt7 : (0 : Int) * 25060980355371287241296828628707514025000000 < (33492714250882001301368245988171948845154561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33492714250882001301368245988171948845154560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G005082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082P08LogPositive.lo = N3.frac (318875809909) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G005082P08LogPositive.hi = N3.frac (159437906699) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G005082P08LogValue.lo = N3.frac (318875809909) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G005082P08LogValue.hi = N3.frac (159437906699) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (318875809909 : Int) * 1099511627776 = (318875809909 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G005082P08LogPositive.lo = q11EdgeS001G005082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159437906699 : Int) * 549755813888 = (159437906699 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G005082P08LogPositive.hi = q11EdgeS001G005082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G005082P08AtanMagnitude : Rat := ((5773466731089298472831 : Rat) / 399745113650000000000)
def q11EdgeS001G005082P08AtanReduced : Rat := ((399745113650000000000 : Rat) / 5773466731089298472831)
def q11EdgeS001G005082P08AtanRatio : Rat := ((399745113650000000000 : Rat) / 5773466731089298472831)
def q11EdgeS001G005082P08AtanDown : Rat := ((76128333473 : Rat) / 1099511627776)
def q11EdgeS001G005082P08AtanUp : Rat := ((38064166737 : Rat) / 549755813888)
def q11EdgeS001G005082P08AtanIndex : Nat := 0
theorem q11EdgeS001G005082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G005082P08AtanArgument = q11EdgeS001G005082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G005082P08AtanArgument = N3.frac (5773466731089298472831) (399745113650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt5 : (0 : Int) * 399745113650000000000 ≤ (5773466731089298472831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5773466731089298472831 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G005082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G005082P08AtanMagnitude = N3.frac (5773466731089298472831) (399745113650000000000) := rfl
  have hInt8 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5773466731089298472831 : Int) * 399745113650000000000 = (5773466731089298472831 : Int) * 399745113650000000000 := rfl
  have hBridge11 : q11EdgeS001G005082P08AtanArgument = q11EdgeS001G005082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G005082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G005082P08AtanMagnitude = q11EdgeS001G005082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G005082P08AtanMagnitude = N3.frac (5773466731089298472831) (399745113650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt5 : (1 : Int) * 399745113650000000000 < (5773466731089298472831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5373721617439298472830 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G005082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5773466731089298472831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5773466731089298472831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 399745113650000000000 * (5773466731089298472831 : Int) = (399745113650000000000 : Int) * 1 * (5773466731089298472831 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G005082P08AtanMagnitude) = N3.frac (399745113650000000000) (5773466731089298472831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G005082P08AtanReduced = N3.frac (399745113650000000000) (5773466731089298472831) := rfl
  have hInt14 : (5773466731089298472831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5773466731089298472831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (399745113650000000000 : Int) * 5773466731089298472831 = (399745113650000000000 : Int) * 5773466731089298472831 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G005082P08AtanMagnitude) = q11EdgeS001G005082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G005082P08AtanIndex_exact : atIdx q11EdgeS001G005082P08AtanReduced = q11EdgeS001G005082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G005082P08AtanReduced = N3.frac (399745113650000000000) (5773466731089298472831) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5773466731089298472831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5773466731089298472830 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (399745113650000000000 : Int) * 8 < (1 : Int) * 5773466731089298472831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2575505821889298472830 rfl
  have hBridge13 : q11EdgeS001G005082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G005082P08AtanIndex]
theorem q11EdgeS001G005082P08AtanRatio_exact : (q11EdgeS001G005082P08AtanReduced - (q11EdgeS001G005082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G005082P08AtanReduced * ((q11EdgeS001G005082P08AtanIndex : Rat) / 4)) = q11EdgeS001G005082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G005082P08AtanReduced = N3.frac (399745113650000000000) (5773466731089298472831) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G005082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G005082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G005082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G005082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5773466731089298472831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5773466731089298472831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((399745113650000000000 : Int) * 1 - (0 : Int) * 5773466731089298472831) * (5773466731089298472831 : Int) = (399745113650000000000 : Int) * 5773466731089298472831 * 1 := rfl
  have hBridge16 : (q11EdgeS001G005082P08AtanReduced - ((q11EdgeS001G005082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (399745113650000000000) (5773466731089298472831) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5773466731089298472831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399745113650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5773466731089298472831 * 1 := rfl
  have hBridge22 : (q11EdgeS001G005082P08AtanReduced * ((q11EdgeS001G005082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G005082P08AtanReduced * ((q11EdgeS001G005082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5773466731089298472831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5773466731089298472831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (399745113650000000000 : Int) * 1 * (5773466731089298472831 : Int) = (399745113650000000000 : Int) * 5773466731089298472831 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082P08AtanReduced - ((q11EdgeS001G005082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082P08AtanReduced * ((q11EdgeS001G005082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (399745113650000000000) (5773466731089298472831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G005082P08AtanRatio = N3.frac (399745113650000000000) (5773466731089298472831) := rfl
  have hInt35 : (5773466731089298472831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5773466731089298472831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (399745113650000000000 : Int) * 5773466731089298472831 = (399745113650000000000 : Int) * 5773466731089298472831 := rfl
  have hBridge38 : ((q11EdgeS001G005082P08AtanReduced - ((q11EdgeS001G005082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082P08AtanReduced * ((q11EdgeS001G005082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G005082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G005082P08AtanDown_exact : rdn q11EdgeS001G005082P08AtanRatio = q11EdgeS001G005082P08AtanDown := by
  have hBridge1 : q11EdgeS001G005082P08AtanRatio = N3.frac (399745113650000000000) (5773466731089298472831) := rfl
  have hInt2 : 0 < (5773466731089298472831 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (76128333473 : Int) * 5773466731089298472831 ≤ (399745113650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5176286061092001627937 rfl
  have hInt4 : (399745113650000000000 : Int) * 1099511627776 < ((76128333473 : Int)+1) * 5773466731089298472831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 597180669997296844893 rfl
  have hBridge5 : (rdn q11EdgeS001G005082P08AtanRatio) = N3.frac (76128333473) 1099511627776 := root129_rdn_cert (76128333473 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082P08AtanDown = N3.frac (76128333473) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76128333473 : Int) * 1099511627776 = (76128333473 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G005082P08AtanRatio) = q11EdgeS001G005082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G005082P08AtanUp_exact : rup q11EdgeS001G005082P08AtanRatio = q11EdgeS001G005082P08AtanUp := by
  have hBridge1 : q11EdgeS001G005082P08AtanRatio = N3.frac (399745113650000000000) (5773466731089298472831) := rfl
  have hInt2 : 0 < (5773466731089298472831 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((76128333474 : Int)-1) * 5773466731089298472831 < (399745113650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5176286061092001627936 rfl
  have hInt4 : (399745113650000000000 : Int) * 1099511627776 ≤ (76128333474 : Int) * 5773466731089298472831 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 597180669997296844894 rfl
  have hBridge5 : (rup q11EdgeS001G005082P08AtanRatio) = N3.frac (76128333474) 1099511627776 := root129_rup_cert (76128333474 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082P08AtanUp = N3.frac (38064166737) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76128333474 : Int) * 549755813888 = (38064166737 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G005082P08AtanRatio) = q11EdgeS001G005082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G005082P08AtanH0 : Rat := ((8933238880872528310184411471687314351651653504456929345802725000004715351690184721112671874217141771150908884012030414990853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G005082P08AtanH1 : Rat := ((2459993051785898795133427754941488064044028716747633257421259635946694619351116179067984189603334203 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G005082P08AtanH2 : Rat := ((1220247855234854034750428000374960679807995764606606912400102342839766913413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G005082P08AtanH3 : Rat := ((144151288611444697333250416545877952166716489239999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G005082P08AtanH4 : Rat := ((13246024307344534291592375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G005082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082P08AtanP1 : Rat := ((5795523157376292241729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G005082P08AtanP2 : Rat := ((33588088667684867450621318288091436168909441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G005082P08AtanP3 : Rat := ((194660545685575864068706963870026036722805179912351282047082263489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G005082P08AtanP4 : Rat := ((1128159700348260614202691209226608160332995316929604723149055445991298851824951258932481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G005082P08AtanP5 : Rat := ((6538275668587043096955103883317388744879685343444865774799624586479159810239998463121091446882381010941699649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G005082P08AtanP6 : Rat := ((37892728046606168146935095458023323186042955042825548218884985143561378989583504488998347246710824838738269971518625331247622453121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G005082P08AtanH6_exact : hsum (-q11EdgeS001G005082P08AtanDown ^ 2) 6 0 = q11EdgeS001G005082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G005082P08AtanDown = N3.frac (76128333473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76128333473 : Int) * (76128333473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5795523157376292241729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P08AtanDown ^ 2) = (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) := pow_two q11EdgeS001G005082P08AtanDown
  have hBridge8 : (q11EdgeS001G005082P08AtanDown ^ 2) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P08AtanDown ^ 2)) = N3.frac (-5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G005082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G005082P08AtanH5_exact : hsum (-q11EdgeS001G005082P08AtanDown ^ 2) 5 1 = q11EdgeS001G005082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G005082P08AtanDown = N3.frac (76128333473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76128333473 : Int) * (76128333473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5795523157376292241729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P08AtanDown ^ 2) = (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) := pow_two q11EdgeS001G005082P08AtanDown
  have hBridge8 : (q11EdgeS001G005082P08AtanDown ^ 2) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P08AtanDown ^ 2)) = N3.frac (-5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5795523157376292241729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P08AtanDown ^ 2)) * q11EdgeS001G005082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082P08AtanDown ^ 2)) * q11EdgeS001G005082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082P08AtanDown ^ 2)) * q11EdgeS001G005082P08AtanH6)) = q11EdgeS001G005082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P08AtanDown ^ 2) 5 0 q11EdgeS001G005082P08AtanH6 q11EdgeS001G005082P08AtanH5 q11EdgeS001G005082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e27bb61c1d1362cd : q11EdgeS001G005082P08AtanH4 = N3.frac (13246024307344534291592375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G005082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P08AtanH4_exact : hsum (-q11EdgeS001G005082P08AtanDown ^ 2) 4 2 = q11EdgeS001G005082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G005082P08AtanDown = N3.frac (76128333473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76128333473 : Int) * (76128333473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5795523157376292241729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P08AtanDown ^ 2) = (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) := pow_two q11EdgeS001G005082P08AtanDown
  have hBridge8 : (q11EdgeS001G005082P08AtanDown ^ 2) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P08AtanDown ^ 2)) = N3.frac (-5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P08AtanH4 = N3.frac (13246024307344534291592375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e27bb61c1d1362cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5795523157376292241729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5795523157376292241729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P08AtanDown ^ 2)) * q11EdgeS001G005082P08AtanH5) = N3.frac (-5795523157376292241729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5795523157376292241729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13246024307344534291592375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082P08AtanDown ^ 2)) * q11EdgeS001G005082P08AtanH5)) = N3.frac (13246024307344534291592375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13246024307344534291592375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13246024307344534291592375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082P08AtanDown ^ 2)) * q11EdgeS001G005082P08AtanH5)) = q11EdgeS001G005082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P08AtanDown ^ 2) 4 1 q11EdgeS001G005082P08AtanH5 q11EdgeS001G005082P08AtanH4 q11EdgeS001G005082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f7bd0fb59c982bab : q11EdgeS001G005082P08AtanH3 = N3.frac (144151288611444697333250416545877952166716489239999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G005082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P08AtanH3_exact : hsum (-q11EdgeS001G005082P08AtanDown ^ 2) 3 3 = q11EdgeS001G005082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G005082P08AtanDown = N3.frac (76128333473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76128333473 : Int) * (76128333473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5795523157376292241729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P08AtanDown ^ 2) = (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) := pow_two q11EdgeS001G005082P08AtanDown
  have hBridge8 : (q11EdgeS001G005082P08AtanDown ^ 2) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P08AtanDown ^ 2)) = N3.frac (-5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P08AtanH3 = N3.frac (144151288611444697333250416545877952166716489239999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f7bd0fb59c982bab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P08AtanH4 = N3.frac (13246024307344534291592375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e27bb61c1d1362cd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5795523157376292241729 : Int) * (13246024307344534291592375 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-76767640616384509844911699004866682745833216375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P08AtanDown ^ 2)) * q11EdgeS001G005082P08AtanH4) = N3.frac (-76767640616384509844911699004866682745833216375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-76767640616384509844911699004866682745833216375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144151288611444697333250416545877952166716489239999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082P08AtanDown ^ 2)) * q11EdgeS001G005082P08AtanH4)) = N3.frac (144151288611444697333250416545877952166716489239999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144151288611444697333250416545877952166716489239999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144151288611444697333250416545877952166716489239999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082P08AtanDown ^ 2)) * q11EdgeS001G005082P08AtanH4)) = q11EdgeS001G005082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P08AtanDown ^ 2) 3 2 q11EdgeS001G005082P08AtanH4 q11EdgeS001G005082P08AtanH3 q11EdgeS001G005082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_36162d1dc9e96b9d : q11EdgeS001G005082P08AtanH2 = N3.frac (1220247855234854034750428000374960679807995764606606912400102342839766913413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G005082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P08AtanH2_exact : hsum (-q11EdgeS001G005082P08AtanDown ^ 2) 2 4 = q11EdgeS001G005082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G005082P08AtanDown = N3.frac (76128333473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76128333473 : Int) * (76128333473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5795523157376292241729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P08AtanDown ^ 2) = (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) := pow_two q11EdgeS001G005082P08AtanDown
  have hBridge8 : (q11EdgeS001G005082P08AtanDown ^ 2) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P08AtanDown ^ 2)) = N3.frac (-5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P08AtanH2 = N3.frac (1220247855234854034750428000374960679807995764606606912400102342839766913413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_36162d1dc9e96b9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P08AtanH3 = N3.frac (144151288611444697333250416545877952166716489239999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f7bd0fb59c982bab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5795523157376292241729 : Int) * (144151288611444697333250416545877952166716489239999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-835432131313261130159433527976370332090115185639405115634150931203718271 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P08AtanDown ^ 2)) * q11EdgeS001G005082P08AtanH3) = N3.frac (-835432131313261130159433527976370332090115185639405115634150931203718271) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-835432131313261130159433527976370332090115185639405115634150931203718271 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220247855234854034750428000374960679807995764606606912400102342839766913413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082P08AtanDown ^ 2)) * q11EdgeS001G005082P08AtanH3)) = N3.frac (1220247855234854034750428000374960679807995764606606912400102342839766913413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220247855234854034750428000374960679807995764606606912400102342839766913413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220247855234854034750428000374960679807995764606606912400102342839766913413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082P08AtanDown ^ 2)) * q11EdgeS001G005082P08AtanH3)) = q11EdgeS001G005082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P08AtanDown ^ 2) 2 3 q11EdgeS001G005082P08AtanH3 q11EdgeS001G005082P08AtanH2 q11EdgeS001G005082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c73287cca34e0a33 : q11EdgeS001G005082P08AtanH1 = N3.frac (2459993051785898795133427754941488064044028716747633257421259635946694619351116179067984189603334203) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G005082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P08AtanH1_exact : hsum (-q11EdgeS001G005082P08AtanDown ^ 2) 1 5 = q11EdgeS001G005082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G005082P08AtanDown = N3.frac (76128333473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76128333473 : Int) * (76128333473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5795523157376292241729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P08AtanDown ^ 2) = (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) := pow_two q11EdgeS001G005082P08AtanDown
  have hBridge8 : (q11EdgeS001G005082P08AtanDown ^ 2) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P08AtanDown ^ 2)) = N3.frac (-5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P08AtanH1 = N3.frac (2459993051785898795133427754941488064044028716747633257421259635946694619351116179067984189603334203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c73287cca34e0a33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P08AtanH2 = N3.frac (1220247855234854034750428000374960679807995764606606912400102342839766913413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_36162d1dc9e96b9d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5795523157376292241729 : Int) * (1220247855234854034750428000374960679807995764606606912400102342839766913413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7071974702752350032822315684344628322095006574300691867573421087969163925523656208537020808411077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P08AtanDown ^ 2)) * q11EdgeS001G005082P08AtanH2) = N3.frac (-7071974702752350032822315684344628322095006574300691867573421087969163925523656208537020808411077) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7071974702752350032822315684344628322095006574300691867573421087969163925523656208537020808411077 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459993051785898795133427754941488064044028716747633257421259635946694619351116179067984189603334203 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082P08AtanDown ^ 2)) * q11EdgeS001G005082P08AtanH2)) = N3.frac (2459993051785898795133427754941488064044028716747633257421259635946694619351116179067984189603334203) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459993051785898795133427754941488064044028716747633257421259635946694619351116179067984189603334203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459993051785898795133427754941488064044028716747633257421259635946694619351116179067984189603334203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082P08AtanDown ^ 2)) * q11EdgeS001G005082P08AtanH2)) = q11EdgeS001G005082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P08AtanDown ^ 2) 1 4 q11EdgeS001G005082P08AtanH2 q11EdgeS001G005082P08AtanH1 q11EdgeS001G005082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4616adc2ae44ce54 : q11EdgeS001G005082P08AtanH0 = N3.frac (8933238880872528310184411471687314351651653504456929345802725000004715351690184721112671874217141771150908884012030414990853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G005082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P08AtanH0_exact : hsum (-q11EdgeS001G005082P08AtanDown ^ 2) 0 6 = q11EdgeS001G005082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G005082P08AtanDown = N3.frac (76128333473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76128333473 : Int) * (76128333473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5795523157376292241729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P08AtanDown ^ 2) = (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) := pow_two q11EdgeS001G005082P08AtanDown
  have hBridge8 : (q11EdgeS001G005082P08AtanDown ^ 2) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P08AtanDown ^ 2)) = N3.frac (-5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P08AtanH0 = N3.frac (8933238880872528310184411471687314351651653504456929345802725000004715351690184721112671874217141771150908884012030414990853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4616adc2ae44ce54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P08AtanH1 = N3.frac (2459993051785898795133427754941488064044028716747633257421259635946694619351116179067984189603334203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c73287cca34e0a33
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5795523157376292241729 : Int) * (2459993051785898795133427754941488064044028716747633257421259635946694619351116179067984189603334203 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-14256946698609952973348459303121792900777067696330126155509670408628658598170018279049274898535814774495606873539649556987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P08AtanDown ^ 2)) * q11EdgeS001G005082P08AtanH1) = N3.frac (-14256946698609952973348459303121792900777067696330126155509670408628658598170018279049274898535814774495606873539649556987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-14256946698609952973348459303121792900777067696330126155509670408628658598170018279049274898535814774495606873539649556987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8933238880872528310184411471687314351651653504456929345802725000004715351690184721112671874217141771150908884012030414990853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082P08AtanDown ^ 2)) * q11EdgeS001G005082P08AtanH1)) = N3.frac (8933238880872528310184411471687314351651653504456929345802725000004715351690184721112671874217141771150908884012030414990853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8933238880872528310184411471687314351651653504456929345802725000004715351690184721112671874217141771150908884012030414990853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8933238880872528310184411471687314351651653504456929345802725000004715351690184721112671874217141771150908884012030414990853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082P08AtanDown ^ 2)) * q11EdgeS001G005082P08AtanH1)) = q11EdgeS001G005082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P08AtanDown ^ 2) 0 5 q11EdgeS001G005082P08AtanH1 q11EdgeS001G005082P08AtanH0 q11EdgeS001G005082P08AtanH1_exact hBridge33
theorem q11EdgeS001G005082P08AtanP0_exact : (q11EdgeS001G005082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G005082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G005082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eac46a6bff9912ad : q11EdgeS001G005082P08AtanP1 = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G005082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P08AtanP1_exact : (q11EdgeS001G005082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G005082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G005082P08AtanP1 = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eac46a6bff9912ad
  have hBridge2 : q11EdgeS001G005082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082P08AtanDown = N3.frac (76128333473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76128333473 : Int) * (76128333473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5795523157376292241729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P08AtanDown ^ 2) = (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) := pow_two q11EdgeS001G005082P08AtanDown
  have hBridge10 : (q11EdgeS001G005082P08AtanDown ^ 2) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5795523157376292241729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5795523157376292241729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P08AtanP0 * (q11EdgeS001G005082P08AtanDown ^ 2)) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5795523157376292241729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5795523157376292241729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P08AtanP0 * (q11EdgeS001G005082P08AtanDown ^ 2)) = q11EdgeS001G005082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P08AtanDown ^ 2) 0 q11EdgeS001G005082P08AtanP0 q11EdgeS001G005082P08AtanP1 q11EdgeS001G005082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_defaf4de931088df : q11EdgeS001G005082P08AtanP2 = N3.frac (33588088667684867450621318288091436168909441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G005082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P08AtanP2_exact : (q11EdgeS001G005082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G005082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G005082P08AtanP2 = N3.frac (33588088667684867450621318288091436168909441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_defaf4de931088df
  have hBridge2 : q11EdgeS001G005082P08AtanP1 = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eac46a6bff9912ad
  have hBridge3 : q11EdgeS001G005082P08AtanDown = N3.frac (76128333473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76128333473 : Int) * (76128333473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5795523157376292241729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P08AtanDown ^ 2) = (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) := pow_two q11EdgeS001G005082P08AtanDown
  have hBridge10 : (q11EdgeS001G005082P08AtanDown ^ 2) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5795523157376292241729 : Int) * (5795523157376292241729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (33588088667684867450621318288091436168909441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P08AtanP1 * (q11EdgeS001G005082P08AtanDown ^ 2)) = N3.frac (33588088667684867450621318288091436168909441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33588088667684867450621318288091436168909441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (33588088667684867450621318288091436168909441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P08AtanP1 * (q11EdgeS001G005082P08AtanDown ^ 2)) = q11EdgeS001G005082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P08AtanDown ^ 2) 1 q11EdgeS001G005082P08AtanP1 q11EdgeS001G005082P08AtanP2 q11EdgeS001G005082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ed46c6b389809096 : q11EdgeS001G005082P08AtanP3 = N3.frac (194660545685575864068706963870026036722805179912351282047082263489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G005082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P08AtanP3_exact : (q11EdgeS001G005082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G005082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G005082P08AtanP3 = N3.frac (194660545685575864068706963870026036722805179912351282047082263489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ed46c6b389809096
  have hBridge2 : q11EdgeS001G005082P08AtanP2 = N3.frac (33588088667684867450621318288091436168909441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_defaf4de931088df
  have hBridge3 : q11EdgeS001G005082P08AtanDown = N3.frac (76128333473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76128333473 : Int) * (76128333473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5795523157376292241729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P08AtanDown ^ 2) = (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) := pow_two q11EdgeS001G005082P08AtanDown
  have hBridge10 : (q11EdgeS001G005082P08AtanDown ^ 2) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33588088667684867450621318288091436168909441 : Int) * (5795523157376292241729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (194660545685575864068706963870026036722805179912351282047082263489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P08AtanP2 * (q11EdgeS001G005082P08AtanDown ^ 2)) = N3.frac (194660545685575864068706963870026036722805179912351282047082263489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (194660545685575864068706963870026036722805179912351282047082263489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (194660545685575864068706963870026036722805179912351282047082263489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P08AtanP2 * (q11EdgeS001G005082P08AtanDown ^ 2)) = q11EdgeS001G005082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P08AtanDown ^ 2) 2 q11EdgeS001G005082P08AtanP2 q11EdgeS001G005082P08AtanP3 q11EdgeS001G005082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c13107fd9e6fce53 : q11EdgeS001G005082P08AtanP4 = N3.frac (1128159700348260614202691209226608160332995316929604723149055445991298851824951258932481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G005082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P08AtanP4_exact : (q11EdgeS001G005082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G005082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G005082P08AtanP4 = N3.frac (1128159700348260614202691209226608160332995316929604723149055445991298851824951258932481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c13107fd9e6fce53
  have hBridge2 : q11EdgeS001G005082P08AtanP3 = N3.frac (194660545685575864068706963870026036722805179912351282047082263489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ed46c6b389809096
  have hBridge3 : q11EdgeS001G005082P08AtanDown = N3.frac (76128333473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76128333473 : Int) * (76128333473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5795523157376292241729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P08AtanDown ^ 2) = (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) := pow_two q11EdgeS001G005082P08AtanDown
  have hBridge10 : (q11EdgeS001G005082P08AtanDown ^ 2) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (194660545685575864068706963870026036722805179912351282047082263489 : Int) * (5795523157376292241729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1128159700348260614202691209226608160332995316929604723149055445991298851824951258932481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P08AtanP3 * (q11EdgeS001G005082P08AtanDown ^ 2)) = N3.frac (1128159700348260614202691209226608160332995316929604723149055445991298851824951258932481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1128159700348260614202691209226608160332995316929604723149055445991298851824951258932481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1128159700348260614202691209226608160332995316929604723149055445991298851824951258932481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P08AtanP3 * (q11EdgeS001G005082P08AtanDown ^ 2)) = q11EdgeS001G005082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P08AtanDown ^ 2) 3 q11EdgeS001G005082P08AtanP3 q11EdgeS001G005082P08AtanP4 q11EdgeS001G005082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ac84e0a062facbc2 : q11EdgeS001G005082P08AtanP5 = N3.frac (6538275668587043096955103883317388744879685343444865774799624586479159810239998463121091446882381010941699649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G005082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P08AtanP5_exact : (q11EdgeS001G005082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G005082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G005082P08AtanP5 = N3.frac (6538275668587043096955103883317388744879685343444865774799624586479159810239998463121091446882381010941699649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ac84e0a062facbc2
  have hBridge2 : q11EdgeS001G005082P08AtanP4 = N3.frac (1128159700348260614202691209226608160332995316929604723149055445991298851824951258932481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c13107fd9e6fce53
  have hBridge3 : q11EdgeS001G005082P08AtanDown = N3.frac (76128333473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76128333473 : Int) * (76128333473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5795523157376292241729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P08AtanDown ^ 2) = (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) := pow_two q11EdgeS001G005082P08AtanDown
  have hBridge10 : (q11EdgeS001G005082P08AtanDown ^ 2) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1128159700348260614202691209226608160332995316929604723149055445991298851824951258932481 : Int) * (5795523157376292241729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6538275668587043096955103883317388744879685343444865774799624586479159810239998463121091446882381010941699649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P08AtanP4 * (q11EdgeS001G005082P08AtanDown ^ 2)) = N3.frac (6538275668587043096955103883317388744879685343444865774799624586479159810239998463121091446882381010941699649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6538275668587043096955103883317388744879685343444865774799624586479159810239998463121091446882381010941699649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6538275668587043096955103883317388744879685343444865774799624586479159810239998463121091446882381010941699649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P08AtanP4 * (q11EdgeS001G005082P08AtanDown ^ 2)) = q11EdgeS001G005082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P08AtanDown ^ 2) 4 q11EdgeS001G005082P08AtanP4 q11EdgeS001G005082P08AtanP5 q11EdgeS001G005082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bda829d754b9a527 : q11EdgeS001G005082P08AtanP6 = N3.frac (37892728046606168146935095458023323186042955042825548218884985143561378989583504488998347246710824838738269971518625331247622453121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G005082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P08AtanP6_exact : (q11EdgeS001G005082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G005082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G005082P08AtanP6 = N3.frac (37892728046606168146935095458023323186042955042825548218884985143561378989583504488998347246710824838738269971518625331247622453121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bda829d754b9a527
  have hBridge2 : q11EdgeS001G005082P08AtanP5 = N3.frac (6538275668587043096955103883317388744879685343444865774799624586479159810239998463121091446882381010941699649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ac84e0a062facbc2
  have hBridge3 : q11EdgeS001G005082P08AtanDown = N3.frac (76128333473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76128333473 : Int) * (76128333473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5795523157376292241729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P08AtanDown ^ 2) = (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanDown) := pow_two q11EdgeS001G005082P08AtanDown
  have hBridge10 : (q11EdgeS001G005082P08AtanDown ^ 2) = N3.frac (5795523157376292241729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6538275668587043096955103883317388744879685343444865774799624586479159810239998463121091446882381010941699649 : Int) * (5795523157376292241729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (37892728046606168146935095458023323186042955042825548218884985143561378989583504488998347246710824838738269971518625331247622453121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P08AtanP5 * (q11EdgeS001G005082P08AtanDown ^ 2)) = N3.frac (37892728046606168146935095458023323186042955042825548218884985143561378989583504488998347246710824838738269971518625331247622453121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37892728046606168146935095458023323186042955042825548218884985143561378989583504488998347246710824838738269971518625331247622453121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (37892728046606168146935095458023323186042955042825548218884985143561378989583504488998347246710824838738269971518625331247622453121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P08AtanP5 * (q11EdgeS001G005082P08AtanDown ^ 2)) = q11EdgeS001G005082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P08AtanDown ^ 2) 5 q11EdgeS001G005082P08AtanP5 q11EdgeS001G005082P08AtanP6 q11EdgeS001G005082P08AtanP5_exact hBridge19
def q11EdgeS001G005082P08AtanSeries : QI := ⟨((10688045049115147856846040136430140727540931584997631963730129894450273452895983574517156903107112341259775598435488318154045591309086043457604823100344864848727 : Rat) / (45045 * 2 ^ 520)), ((10688045049255787011336965957271109073653855475566518533871616081753117809371510969413962485314775740590638472406197478210571517621213130527216863624704207111337 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G005082P08AtanShifted : QI := ⟨((10688045049115147856846040136430140727540931584997631963730129894450273452895983574517156903107112341259775598435488318154045591309086043457604823100344864848727 : Rat) / (45045 * 2 ^ 520)), ((10688045049255787011336965957271109073653855475566518533871616081753117809371510969413962485314775740590638472406197478210571517621213130527216863624704207111337 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G005082P08AtanPositive : QI := ⟨((4428416314570735040227821151009650639535494116734472650332751776275206456018300366047730511032844449122129400683766376209877654660755677913833152474170250503361729277239749307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4428416314573417519232947872341102563528439276537966912338009201011996776164688637593032664886223354256340266114687877581812673337107229450303898331370442627040956968144999749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G005082P08AtanValue : QI := ⟨((1651101795649 : Rat) / 1099511627776), ((1651101795651 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cd00a510e616f07d : q11EdgeS001G005082P08AtanSeries.lo = N3.frac (10688045049115147856846040136430140727540931584997631963730129894450273452895983574517156903107112341259775598435488318154045591309086043457604823100344864848727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_31f51ef2600869a8 : q11EdgeS001G005082P08AtanSeries.hi = N3.frac (10688045049255787011336965957271109073653855475566518533871616081753117809371510969413962485314775740590638472406197478210571517621213130527216863624704207111337) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P08AtanSeries_exact : atser q11EdgeS001G005082P08AtanRatio = q11EdgeS001G005082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G005082P08AtanRatio q11EdgeS001G005082P08AtanDown q11EdgeS001G005082P08AtanUp q11EdgeS001G005082P08AtanH0 q11EdgeS001G005082P08AtanP6 q11EdgeS001G005082P08AtanSeries
    q11EdgeS001G005082P08AtanDown_exact q11EdgeS001G005082P08AtanUp_exact q11EdgeS001G005082P08AtanH0_exact q11EdgeS001G005082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P08AtanDown = N3.frac (76128333473) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G005082P08AtanUp = N3.frac (38064166737) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G005082P08AtanH0 = N3.frac (8933238880872528310184411471687314351651653504456929345802725000004715351690184721112671874217141771150908884012030414990853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4616adc2ae44ce54
  have hBridge7 : q11EdgeS001G005082P08AtanP6 = N3.frac (37892728046606168146935095458023323186042955042825548218884985143561378989583504488998347246710824838738269971518625331247622453121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bda829d754b9a527
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (76128333473 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76128333473 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G005082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (76128333473 : Int) * (8933238880872528310184411471687314351651653504456929345802725000004715351690184721112671874217141771150908884012030414990853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (680072588517033156402352058642858564946315866319146209002869581672472896865912856629834988046430479567094242529106129576242235428722469 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanH0) = N3.frac (680072588517033156402352058642858564946315866319146209002869581672472896865912856629834988046430479567094242529106129576242235428722469) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (76128333473 : Int) * (37892728046606168146935095458023323186042955042825548218884985143561378989583504488998347246710824838738269971518625331247622453121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2884710236933734254588585409915487220918730900802570330971317345241691438562748823118458638943453075722358464958872121447764089249597797619233 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanP6) = N3.frac (2884710236933734254588585409915487220918730900802570330971317345241691438562748823118458638943453075722358464958872121447764089249597797619233) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2884710236933734254588585409915487220918730900802570330971317345241691438562748823118458638943453075722358464958872121447764089249597797619233 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2884710236933734254588585409915487220918730900802570330971317345241691438562748823118458638943453075722358464958872121447764089249597797619233 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanP6) / (13 : Rat)) = N3.frac (2884710236933734254588585409915487220918730900802570330971317345241691438562748823118458638943453075722358464958872121447764089249597797619233) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((680072588517033156402352058642858564946315866319146209002869581672472896865912856629834988046430479567094242529106129576242235428722469 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2884710236933734254588585409915487220918730900802570330971317345241691438562748823118458638943453075722358464958872121447764089249597797619233 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10688045049115147856846040136430140727540931584997631963730129894450273452895983574517156903107112341259775598435488318154045591309086043457604823100344864848727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanH0) - ((q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanP6) / (13 : Rat))) = N3.frac (10688045049115147856846040136430140727540931584997631963730129894450273452895983574517156903107112341259775598435488318154045591309086043457604823100344864848727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((680072588517033156402352058642858564946315866319146209002869581672472896865912856629834988046430479567094242529106129576242235428722469 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2884710236933734254588585409915487220918730900802570330971317345241691438562748823118458638943453075722358464958872121447764089249597797619233 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10688045049115167847887982087208525026437822299324072930535272456262667084125186099438826142956456552178143476565303074098207756292887676462743322813082366133417 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanH0) + ((q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanP6) / (13 : Rat))) = N3.frac (10688045049115167847887982087208525026437822299324072930535272456262667084125186099438826142956456552178143476565303074098207756292887676462743322813082366133417) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((38064166737 : Int) * 1099511627776 - (76128333473 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G005082P08AtanUp - q11EdgeS001G005082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10688045049115167847887982087208525026437822299324072930535272456262667084125186099438826142956456552178143476565303074098207756292887676462743322813082366133417 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10688045049255787011336965957271109073653855475566518533871616081753117809371510969413962485314775740590638472406197478210571517621213130527216863624704207111337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanH0) + ((q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G005082P08AtanUp - q11EdgeS001G005082P08AtanDown)) = N3.frac (10688045049255787011336965957271109073653855475566518533871616081753117809371510969413962485314775740590638472406197478210571517621213130527216863624704207111337) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G005082P08AtanSeries.lo = N3.frac (10688045049115147856846040136430140727540931584997631963730129894450273452895983574517156903107112341259775598435488318154045591309086043457604823100344864848727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd00a510e616f07d
  have hBridge52 : q11EdgeS001G005082P08AtanSeries.hi = N3.frac (10688045049255787011336965957271109073653855475566518533871616081753117809371510969413962485314775740590638472406197478210571517621213130527216863624704207111337) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31f51ef2600869a8
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10688045049115147856846040136430140727540931584997631963730129894450273452895983574517156903107112341259775598435488318154045591309086043457604823100344864848727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10688045049115147856846040136430140727540931584997631963730129894450273452895983574517156903107112341259775598435488318154045591309086043457604823100344864848727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanH0) - ((q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanP6) / (13 : Rat))) = q11EdgeS001G005082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10688045049255787011336965957271109073653855475566518533871616081753117809371510969413962485314775740590638472406197478210571517621213130527216863624704207111337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10688045049255787011336965957271109073653855475566518533871616081753117809371510969413962485314775740590638472406197478210571517621213130527216863624704207111337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanH0) + ((q11EdgeS001G005082P08AtanDown * q11EdgeS001G005082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G005082P08AtanUp - q11EdgeS001G005082P08AtanDown)) = q11EdgeS001G005082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_40b5185af8129c56 : q11EdgeS001G005082P08AtanShifted.lo = N3.frac (10688045049115147856846040136430140727540931584997631963730129894450273452895983574517156903107112341259775598435488318154045591309086043457604823100344864848727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_baaa4d4bb2f9493b : q11EdgeS001G005082P08AtanShifted.hi = N3.frac (10688045049255787011336965957271109073653855475566518533871616081753117809371510969413962485314775740590638472406197478210571517621213130527216863624704207111337) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P08AtanShifted_exact : atanS q11EdgeS001G005082P08AtanReduced = q11EdgeS001G005082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G005082P08AtanReduced q11EdgeS001G005082P08AtanRatio q11EdgeS001G005082P08AtanIndex q11EdgeS001G005082P08AtanSeries q11EdgeS001G005082P08AtanShifted
    q11EdgeS001G005082P08AtanIndex_exact q11EdgeS001G005082P08AtanRatio_exact q11EdgeS001G005082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P08AtanSeries.lo = N3.frac (10688045049115147856846040136430140727540931584997631963730129894450273452895983574517156903107112341259775598435488318154045591309086043457604823100344864848727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd00a510e616f07d
  have hBridge5 : q11EdgeS001G005082P08AtanSeries.hi = N3.frac (10688045049255787011336965957271109073653855475566518533871616081753117809371510969413962485314775740590638472406197478210571517621213130527216863624704207111337) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31f51ef2600869a8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10688045049115147856846040136430140727540931584997631963730129894450273452895983574517156903107112341259775598435488318154045591309086043457604823100344864848727 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10688045049115147856846040136430140727540931584997631963730129894450273452895983574517156903107112341259775598435488318154045591309086043457604823100344864848727 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G005082P08AtanSeries.lo) = N3.frac (10688045049115147856846040136430140727540931584997631963730129894450273452895983574517156903107112341259775598435488318154045591309086043457604823100344864848727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10688045049255787011336965957271109073653855475566518533871616081753117809371510969413962485314775740590638472406197478210571517621213130527216863624704207111337 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10688045049255787011336965957271109073653855475566518533871616081753117809371510969413962485314775740590638472406197478210571517621213130527216863624704207111337 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G005082P08AtanSeries.hi) = N3.frac (10688045049255787011336965957271109073653855475566518533871616081753117809371510969413962485314775740590638472406197478210571517621213130527216863624704207111337) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G005082P08AtanShifted.lo = N3.frac (10688045049115147856846040136430140727540931584997631963730129894450273452895983574517156903107112341259775598435488318154045591309086043457604823100344864848727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40b5185af8129c56
  have hBridge17 : q11EdgeS001G005082P08AtanShifted.hi = N3.frac (10688045049255787011336965957271109073653855475566518533871616081753117809371510969413962485314775740590638472406197478210571517621213130527216863624704207111337) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_baaa4d4bb2f9493b
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (10688045049115147856846040136430140727540931584997631963730129894450273452895983574517156903107112341259775598435488318154045591309086043457604823100344864848727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10688045049115147856846040136430140727540931584997631963730129894450273452895983574517156903107112341259775598435488318154045591309086043457604823100344864848727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G005082P08AtanSeries.lo) = q11EdgeS001G005082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (10688045049255787011336965957271109073653855475566518533871616081753117809371510969413962485314775740590638472406197478210571517621213130527216863624704207111337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10688045049255787011336965957271109073653855475566518533871616081753117809371510969413962485314775740590638472406197478210571517621213130527216863624704207111337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G005082P08AtanSeries.hi) = q11EdgeS001G005082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G005082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3e23b3b34843ddd9 : q11EdgeS001G005082P08AtanPositive.lo = N3.frac (4428416314570735040227821151009650639535494116734472650332751776275206456018300366047730511032844449122129400683766376209877654660755677913833152474170250503361729277239749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b3d4c86ec11cc366 : q11EdgeS001G005082P08AtanPositive.hi = N3.frac (4428416314573417519232947872341102563528439276537966912338009201011996776164688637593032664886223354256340266114687877581812673337107229450303898331370442627040956968144999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P08AtanPositive_exact : atanP q11EdgeS001G005082P08AtanMagnitude = q11EdgeS001G005082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G005082P08AtanMagnitude q11EdgeS001G005082P08AtanReduced q11EdgeS001G005082P08AtanShifted q11EdgeS001G005082P08AtanPositive
    q11EdgeS001G005082P08AtanReduced_exact q11EdgeS001G005082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P08AtanMagnitude = N3.frac (5773466731089298472831) (399745113650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt7 : (1 : Int) * 399745113650000000000 < (5773466731089298472831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5373721617439298472830 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G005082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G005082P08AtanShifted.lo = N3.frac (10688045049115147856846040136430140727540931584997631963730129894450273452895983574517156903107112341259775598435488318154045591309086043457604823100344864848727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40b5185af8129c56
  have hBridge24 : q11EdgeS001G005082P08AtanShifted.hi = N3.frac (10688045049255787011336965957271109073653855475566518533871616081753117809371510969413962485314775740590638472406197478210571517621213130527216863624704207111337) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_baaa4d4bb2f9493b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10688045049255787011336965957271109073653855475566518533871616081753117809371510969413962485314775740590638472406197478210571517621213130527216863624704207111337 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4428416314570735040227821151009650639535494116734472650332751776275206456018300366047730511032844449122129400683766376209877654660755677913833152474170250503361729277239749307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082P08AtanShifted.hi) = N3.frac (4428416314570735040227821151009650639535494116734472650332751776275206456018300366047730511032844449122129400683766376209877654660755677913833152474170250503361729277239749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10688045049115147856846040136430140727540931584997631963730129894450273452895983574517156903107112341259775598435488318154045591309086043457604823100344864848727 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4428416314573417519232947872341102563528439276537966912338009201011996776164688637593032664886223354256340266114687877581812673337107229450303898331370442627040956968144999749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082P08AtanShifted.lo) = N3.frac (4428416314573417519232947872341102563528439276537966912338009201011996776164688637593032664886223354256340266114687877581812673337107229450303898331370442627040956968144999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G005082P08AtanPositive.lo = N3.frac (4428416314570735040227821151009650639535494116734472650332751776275206456018300366047730511032844449122129400683766376209877654660755677913833152474170250503361729277239749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e23b3b34843ddd9
  have hBridge46 : q11EdgeS001G005082P08AtanPositive.hi = N3.frac (4428416314573417519232947872341102563528439276537966912338009201011996776164688637593032664886223354256340266114687877581812673337107229450303898331370442627040956968144999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3d4c86ec11cc366
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4428416314570735040227821151009650639535494116734472650332751776275206456018300366047730511032844449122129400683766376209877654660755677913833152474170250503361729277239749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4428416314570735040227821151009650639535494116734472650332751776275206456018300366047730511032844449122129400683766376209877654660755677913833152474170250503361729277239749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082P08AtanShifted.hi) = q11EdgeS001G005082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4428416314573417519232947872341102563528439276537966912338009201011996776164688637593032664886223354256340266114687877581812673337107229450303898331370442627040956968144999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4428416314573417519232947872341102563528439276537966912338009201011996776164688637593032664886223354256340266114687877581812673337107229450303898331370442627040956968144999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082P08AtanShifted.lo) = q11EdgeS001G005082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G005082P08AtanValue_exact : atanI q11EdgeS001G005082P08AtanArgument = q11EdgeS001G005082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G005082P08AtanArgument q11EdgeS001G005082P08AtanMagnitude q11EdgeS001G005082P08AtanPositive q11EdgeS001G005082P08AtanValue
    q11EdgeS001G005082P08AtanMagnitude_exact q11EdgeS001G005082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P08AtanArgument = N3.frac (5773466731089298472831) (399745113650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt7 : (0 : Int) * 399745113650000000000 ≤ (5773466731089298472831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5773466731089298472831 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G005082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082P08AtanPositive.lo = N3.frac (4428416314570735040227821151009650639535494116734472650332751776275206456018300366047730511032844449122129400683766376209877654660755677913833152474170250503361729277239749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e23b3b34843ddd9
  have hBridge10 : q11EdgeS001G005082P08AtanPositive.hi = N3.frac (4428416314573417519232947872341102563528439276537966912338009201011996776164688637593032664886223354256340266114687877581812673337107229450303898331370442627040956968144999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3d4c86ec11cc366
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1651101795649 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4428416314570735040227821151009650639535494116734472650332751776275206456018300366047730511032844449122129400683766376209877654660755677913833152474170250503361729277239749307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1859280695755018226747986063805733039897037302929882012266551571134920891289767624855072811395539773935201423638888260353101855003647102878955728180534196160112748749737951232 rfl
  have hInt13 : (4428416314570735040227821151009650639535494116734472650332751776275206456018300366047730511032844449122129400683766376209877654660755677913833152474170250503361729277239749307 : Int) * 1099511627776 < ((1651101795649 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1089716902898615983946896534066251036334935516350315056578945622382886045891203681639265214780867281242032390091630607619101971418541047722787942324734642239887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G005082P08AtanPositive.lo) = N3.frac (1651101795649) 1099511627776 := root129_rdn_cert (1651101795649 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1651101795651 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4428416314573417519232947872341102563528439276537966912338009201011996776164688637593032664886223354256340266114687877581812673337107229450303898331370442627040956968144999749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1859699954503210436351750440903911159505484793726105885679187635372649008199070427448165607036005113936155267042458980113153375269562559932203749481747310265878453218101428223 rfl
  have hInt17 : (4428416314573417519232947872341102563528439276537966912338009201011996776164688637593032664886223354256340266114687877581812673337107229450303898331370442627040956968144999749 : Int) * 1099511627776 ≤ (1651101795651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1089297644150423774343132156968072916726488025554091183166309558145157928981900879046172419140401941241078546688059887859050451152625590669539921023521528134121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G005082P08AtanPositive.hi) = N3.frac (1651101795651) 1099511627776 := root129_rup_cert (1651101795651 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G005082P08AtanValue.lo = N3.frac (1651101795649) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G005082P08AtanValue.hi = N3.frac (1651101795651) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1651101795649 : Int) * 1099511627776 = (1651101795649 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G005082P08AtanPositive.lo) = q11EdgeS001G005082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1651101795651 : Int) * 1099511627776 = (1651101795651 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G005082P08AtanPositive.hi) = q11EdgeS001G005082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G005082P08 : EV := ⟨⟨((-476166067037 : Rat) / 549755813888), ((-952332132061 : Rat) / 1099511627776)⟩, ⟨((318875809909 : Rat) / 2199023255552), ((159437906699 : Rat) / 1099511627776)⟩, ⟨((1651101795649 : Rat) / 1099511627776), ((1651101795651 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G005082P08AtU_exact : edge q11EdgeS001G005082P08U q11EdgeS001G005082Y = q11EdgeS001G005082P08 := by
  refine q11Edge082_exact q11EdgeS001G005082P08U q11EdgeS001G005082Y q11EdgeS001G005082P08LogArgument q11EdgeS001G005082P08AtanArgument q11EdgeS001G005082P08LogValue q11EdgeS001G005082P08AtanValue q11EdgeS001G005082P08
    q11EdgeS001G005082P08LogArgument_exact q11EdgeS001G005082P08AtanArgument_exact q11EdgeS001G005082P08LogValue_exact q11EdgeS001G005082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P08U = N3.frac (5773466731089298472831) (5006094321461720845000) := rfl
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
  have hInt18 : (0 : Int) * 5006094321461720845000 ≤ (5773466731089298472831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5773466731089298472831 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G005082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001218864292344169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001218864292344168 rfl
  have hInt22 : (0 : Int) * 1001218864292344169 ≤ (79949022730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79949022730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G005082P08LogValue.lo = N3.frac (318875809909) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G005082P08LogValue.hi = N3.frac (159437906699) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (318875809909 : Int) * (2199023255552 : Int) = (318875809909 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P08LogValue.lo) = N3.frac (318875809909) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (159437906699 : Int) * (1099511627776 : Int) = (159437906699 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P08LogValue.hi) = N3.frac (159437906699) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G005082P08AtanValue.lo = N3.frac (1651101795649) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G005082P08AtanValue.hi = N3.frac (1651101795651) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((318875809909 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880147445643 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1880147445643) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5773466731089298472831 : Int) * (-1880147445643 : Int) * (11008517832381133795920120381440000 : Int) = (-10854968726962385698626025484825333 : Int) * 5006094321461720845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10854968726962385698626025484825333) (11008517832381133795920120381440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79949022730000000 : Int) * (1651101795649 : Int) * (8600404556547760778062594048 : Int) = (1031281054608482157045078125 : Int) * 1001218864292344169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G005082Y * q11EdgeS001G005082P08AtanValue.lo) = N3.frac (1031281054608482157045078125) (8600404556547760778062594048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10854968726962385698626025484825333 : Int) * 8600404556547760778062594048 + (1031281054608482157045078125 : Int) * 11008517832381133795920120381440000) * (11008517832381133795920120381440000 : Int) = (-9534928977063528537608325484825333 : Int) * 11008517832381133795920120381440000 * 8600404556547760778062594048 := rfl
  have hBridge57 : ((q11EdgeS001G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P08AtanValue.lo)) = N3.frac (-9534928977063528537608325484825333) (11008517832381133795920120381440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((159437906699 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-940073721077 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P08LogValue.hi) - (1 : Rat)) = N3.frac (-940073721077) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5504258916190566897960060190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5773466731089298472831 : Int) * (-940073721077 : Int) * (5504258916190566897960060190720000 : Int) = (-5427484353409380136927731556558987 : Int) * 5006094321461720845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P08LogValue.hi) - (1 : Rat))) = N3.frac (-5427484353409380136927731556558987) (5504258916190566897960060190720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79949022730000000 : Int) * (1651101795651 : Int) * (8600404556547760778062594048 : Int) = (1031281054609731360525234375 : Int) * 1001218864292344169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G005082Y * q11EdgeS001G005082P08AtanValue.hi) = N3.frac (1031281054609731360525234375) (8600404556547760778062594048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5504258916190566897960060190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5504258916190566897960060190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5427484353409380136927731556558987 : Int) * 8600404556547760778062594048 + (1031281054609731360525234375 : Int) * 5504258916190566897960060190720000) * (5504258916190566897960060190720000 : Int) = (-4767464478459152066191581556558987 : Int) * 5504258916190566897960060190720000 * 8600404556547760778062594048 := rfl
  have hBridge77 : ((q11EdgeS001G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P08AtanValue.hi)) = N3.frac (-4767464478459152066191581556558987) (5504258916190566897960060190720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11008517832381133795920120381440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-952332134074 : Int) * 11008517832381133795920120381440000 ≤ (-9534928977063528537608325484825333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3538937856373849541811827315310592 rfl
  have hInt80 : (-9534928977063528537608325484825333 : Int) * 1099511627776 < ((-952332134074 : Int)+1) * 11008517832381133795920120381440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7469579976007284254108293066129407 rfl
  have hBridge81 : (rdn ((q11EdgeS001G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P08AtanValue.lo))) = N3.frac (-952332134074) 1099511627776 := root129_rdn_cert (-952332134074 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5504258916190566897960060190720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-952332132061 : Int)-1) * 5504258916190566897960060190720000 < (-4767464478459152066191581556558987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2154768403726185630196341133017087 rfl
  have hInt84 : (-4767464478459152066191581556558987 : Int) * 1099511627776 ≤ (-952332132061 : Int) * 5504258916190566897960060190720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3349490512464381267763719057702912 rfl
  have hBridge85 : (rup ((q11EdgeS001G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P08AtanValue.hi))) = N3.frac (-952332132061) 1099511627776 := root129_rup_cert (-952332132061 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G005082P08.g.lo = N3.frac (-476166067037) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-952332134074 : Int) * 549755813888 = (-476166067037 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P08AtanValue.lo))) = q11EdgeS001G005082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G005082P08.g.hi = N3.frac (-952332132061) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-952332132061 : Int) * 1099511627776 = (-952332132061 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P08AtanValue.hi))) = q11EdgeS001G005082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G005082P08.l.lo = N3.frac (318875809909) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (318875809909 : Int) * 2199023255552 = (318875809909 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P08LogValue.lo) = q11EdgeS001G005082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G005082P08.l.hi = N3.frac (159437906699) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (159437906699 : Int) * 1099511627776 = (159437906699 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P08LogValue.hi) = q11EdgeS001G005082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G005082P08.a.lo = N3.frac (1651101795649) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1651101795649 : Int) * 1099511627776 = (1651101795649 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G005082P08AtanValue.lo = q11EdgeS001G005082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G005082P08.a.hi = N3.frac (1651101795651) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1651101795651 : Int) * 1099511627776 = (1651101795651 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G005082P08AtanValue.hi = q11EdgeS001G005082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G005082P08_exact : edge (q11EdgeS001G005082X - pinnedEdge 8) q11EdgeS001G005082Y = q11EdgeS001G005082P08 := by
  rw [q11EdgeS001G005082P08U_exact]
  exact q11EdgeS001G005082P08AtU_exact

end Li2Lean.P0.Q11Data
end
