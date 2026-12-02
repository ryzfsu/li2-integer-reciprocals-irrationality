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
def q11EdgeS001G005082E2U : Rat := ((2018895989993007839081 : Rat) / 5006094321461720845000)
def q11EdgeS001G005082E2LogArgument : Rat := ((4235737174296898625040941260694317190924561 : Rat) / 25060980355371287241296828628707514025000000)
def q11EdgeS001G005082E2AtanArgument : Rat := ((2018895989993007839081 : Rat) / 399745113650000000000)
theorem q11EdgeS001G005082E2U_exact : q11EdgeS001G005082X - 2 = q11EdgeS001G005082E2U := by
  have hBridge1 : q11EdgeS001G005082X = N3.frac (12031084632916449529081) (5006094321461720845000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031084632916449529081 : Int) * 1 - (2 : Int) * 5006094321461720845000) * (5006094321461720845000 : Int) = (2018895989993007839081 : Int) * 5006094321461720845000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G005082X - (2 : Rat)) = N3.frac (2018895989993007839081) (5006094321461720845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G005082E2U = N3.frac (2018895989993007839081) (5006094321461720845000) := rfl
  have hInt9 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2018895989993007839081 : Int) * 5006094321461720845000 = (2018895989993007839081 : Int) * 5006094321461720845000 := rfl
  have hBridge12 : (q11EdgeS001G005082X - (2 : Rat)) = q11EdgeS001G005082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G005082E2LogArgument_exact : q11EdgeS001G005082E2U ^ 2 + q11EdgeS001G005082Y ^ 2 = q11EdgeS001G005082E2LogArgument := by
  have hBridge1 : q11EdgeS001G005082E2U = N3.frac (2018895989993007839081) (5006094321461720845000) := rfl
  have hInt2 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2018895989993007839081 : Int) * (2018895989993007839081 : Int) * (25060980355371287241296828628707514025000000 : Int) = (4075941018409847208718441260694317190924561 : Int) * 5006094321461720845000 * 5006094321461720845000 := rfl
  have hBridge6 : (q11EdgeS001G005082E2U * q11EdgeS001G005082E2U) = N3.frac (4075941018409847208718441260694317190924561) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E2U ^ 2) = (q11EdgeS001G005082E2U * q11EdgeS001G005082E2U) := pow_two q11EdgeS001G005082E2U
  have hBridge8 : (q11EdgeS001G005082E2U ^ 2) = N3.frac (4075941018409847208718441260694317190924561) (25060980355371287241296828628707514025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4075941018409847208718441260694317190924561 : Int) * 1002439214214851489651873145148300561 + (6391846235482056652900000000000000 : Int) * 25060980355371287241296828628707514025000000) * (25060980355371287241296828628707514025000000 : Int) = (4235737174296898625040941260694317190924561 : Int) * 25060980355371287241296828628707514025000000 * 1002439214214851489651873145148300561 := rfl
  have hBridge21 : ((q11EdgeS001G005082E2U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = N3.frac (4235737174296898625040941260694317190924561) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G005082E2LogArgument = N3.frac (4235737174296898625040941260694317190924561) (25060980355371287241296828628707514025000000) := rfl
  have hInt23 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4235737174296898625040941260694317190924561 : Int) * 25060980355371287241296828628707514025000000 = (4235737174296898625040941260694317190924561 : Int) * 25060980355371287241296828628707514025000000 := rfl
  have hBridge26 : ((q11EdgeS001G005082E2U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = q11EdgeS001G005082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G005082E2AtanArgument_exact : q11EdgeS001G005082E2U / q11EdgeS001G005082Y = q11EdgeS001G005082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G005082E2U = N3.frac (2018895989993007839081) (5006094321461720845000) := rfl
  have hBridge2 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79949022730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2018895989993007839081 : Int) * 1001218864292344169 * (399745113650000000000 : Int) = (2018895989993007839081 : Int) * 5006094321461720845000 * (79949022730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G005082E2U / q11EdgeS001G005082Y) = N3.frac (2018895989993007839081) (399745113650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G005082E2AtanArgument = N3.frac (2018895989993007839081) (399745113650000000000) := rfl
  have hInt10 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2018895989993007839081 : Int) * 399745113650000000000 = (2018895989993007839081 : Int) * 399745113650000000000 := rfl
  have hBridge13 : (q11EdgeS001G005082E2U / q11EdgeS001G005082Y) = q11EdgeS001G005082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G005082E2LogK : Int := -2
def q11EdgeS001G005082E2LogDown : Rat := ((743345584937 : Rat) / 1099511627776)
def q11EdgeS001G005082E2LogUp : Rat := ((371672792469 : Rat) / 549755813888)
def q11EdgeS001G005082E2LogY : Rat := ((-356166042839 : Rat) / 1842857212713)
theorem q11EdgeS001G005082E2LogK_exact : logRed q11EdgeS001G005082E2LogArgument = q11EdgeS001G005082E2LogK := by
  have hBridge1 : q11EdgeS001G005082E2LogArgument = N3.frac (4235737174296898625040941260694317190924561) (25060980355371287241296828628707514025000000) := rfl
  have hInt2 : (25060980355371287241296828628707514025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4855476233932154541437909716298269864813041 : Int) * 4235737174296898625040941260694317190924561 + (-820659084015982468755477602776958700344168 : Int) * 25060980355371287241296828628707514025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G005082E2LogArgument.num = (4235737174296898625040941260694317190924561 : Int) ∧ q11EdgeS001G005082E2LogArgument.den = (25060980355371287241296828628707514025000000 : Nat) := N3.canonical hInt2 (4855476233932154541437909716298269864813041) (-820659084015982468755477602776958700344168) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4235737174296898625040941260694317190924561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4235737174296898625040941260694317190924561 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4235737174296898625040941260694317190924561 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25060980355371287241296828628707514025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25060980355371287241296828628707514025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25060980355371287241296828628707514025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3132622544421410905162103578588439253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4235737174296898625040941260694317190924561 : Int) * 8 * (3132622544421410905162103578588439253125000 : Int) = (4235737174296898625040941260694317190924561 : Int) * 25060980355371287241296828628707514025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G005082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4235737174296898625040941260694317190924561) (3132622544421410905162103578588439253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (3132622544421410905162103578588439253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3132622544421410905162103578588439253124999 rfl
  have hInt42 : (4 : Int) * 3132622544421410905162103578588439253125000 < (4235737174296898625040941260694317190924561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176721345205052254474409467729194560273682 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G005082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G005082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G005082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4235737174296898625040941260694317190924561 : Int) - (Nat.log2 25060980355371287241296828628707514025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G005082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G005082E2LogDown_exact : rdn (q11EdgeS001G005082E2LogArgument / pow2z q11EdgeS001G005082E2LogK) = q11EdgeS001G005082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G005082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G005082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G005082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G005082E2LogArgument = N3.frac (4235737174296898625040941260694317190924561) (25060980355371287241296828628707514025000000) := rfl
  have hInt11 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6265245088842821810324207157176878506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4235737174296898625040941260694317190924561 : Int) * 4 * (6265245088842821810324207157176878506250000 : Int) = (4235737174296898625040941260694317190924561 : Int) * 25060980355371287241296828628707514025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G005082E2LogArgument / pow2z q11EdgeS001G005082E2LogK) = N3.frac (4235737174296898625040941260694317190924561) (6265245088842821810324207157176878506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6265245088842821810324207157176878506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (743345584937 : Int) * 6265245088842821810324207157176878506250000 ≤ (4235737174296898625040941260694317190924561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2963724478112565326801611746134779171956336 rfl
  have hInt19 : (4235737174296898625040941260694317190924561 : Int) * 1099511627776 < ((743345584937 : Int)+1) * 6265245088842821810324207157176878506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3301520610730256483522595411042099334293663 rfl
  have hBridge20 : (rdn (q11EdgeS001G005082E2LogArgument / pow2z q11EdgeS001G005082E2LogK)) = N3.frac (743345584937) 1099511627776 := root129_rdn_cert (743345584937 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G005082E2LogDown = N3.frac (743345584937) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (743345584937 : Int) * 1099511627776 = (743345584937 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G005082E2LogArgument / pow2z q11EdgeS001G005082E2LogK)) = q11EdgeS001G005082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G005082E2LogUp_exact : rup (q11EdgeS001G005082E2LogArgument / pow2z q11EdgeS001G005082E2LogK) = q11EdgeS001G005082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS001G005082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G005082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G005082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G005082E2LogArgument = N3.frac (4235737174296898625040941260694317190924561) (25060980355371287241296828628707514025000000) := rfl
  have hInt18 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6265245088842821810324207157176878506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4235737174296898625040941260694317190924561 : Int) * 4 * (6265245088842821810324207157176878506250000 : Int) = (4235737174296898625040941260694317190924561 : Int) * 25060980355371287241296828628707514025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G005082E2LogArgument / pow2z q11EdgeS001G005082E2LogK) = N3.frac (4235737174296898625040941260694317190924561) (6265245088842821810324207157176878506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6265245088842821810324207157176878506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((743345584938 : Int)-1) * 6265245088842821810324207157176878506250000 < (4235737174296898625040941260694317190924561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2963724478112565326801611746134779171956335 rfl
  have hInt26 : (4235737174296898625040941260694317190924561 : Int) * 1099511627776 ≤ (743345584938 : Int) * 6265245088842821810324207157176878506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3301520610730256483522595411042099334293664 rfl
  have hBridge27 : (rup (q11EdgeS001G005082E2LogArgument / pow2z q11EdgeS001G005082E2LogK)) = N3.frac (743345584938) 1099511627776 := root129_rup_cert (743345584938 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G005082E2LogUp = N3.frac (371672792469) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (743345584938 : Int) * 549755813888 = (371672792469 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G005082E2LogArgument / pow2z q11EdgeS001G005082E2LogK)) = q11EdgeS001G005082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G005082E2LogY_exact : logCoordinate q11EdgeS001G005082E2LogDown = q11EdgeS001G005082E2LogY := by
  have hBridge1 : q11EdgeS001G005082E2LogDown = N3.frac (743345584937) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((743345584937 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-356166042839 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G005082E2LogDown - (1 : Rat)) = N3.frac (-356166042839) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((743345584937 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1842857212713 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G005082E2LogDown + (1 : Rat)) = N3.frac (1842857212713) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-356166042839 : Int) * 1099511627776 * (1842857212713 : Int) = (-356166042839 : Int) * 1099511627776 * (1842857212713 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G005082E2LogDown - (1 : Rat)) / (q11EdgeS001G005082E2LogDown + (1 : Rat))) = N3.frac (-356166042839) (1842857212713) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G005082E2LogDown = ((q11EdgeS001G005082E2LogDown - (1 : Rat)) / (q11EdgeS001G005082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G005082E2LogDown = N3.frac (-356166042839) (1842857212713) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G005082E2LogY = N3.frac (-356166042839) (1842857212713) := rfl
  have hInt23 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-356166042839 : Int) * 1842857212713 = (-356166042839 : Int) * 1842857212713 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G005082E2LogDown = q11EdgeS001G005082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G005082E2LogH0 : Rat := ((6523952166862623278920068729535430336755087734204962365050608929982793769989472701805867482071083266556216053008291853714724 : Rat) / 6441897834415076199346466661263023294444638788249403557877463406151580694463530500512956819788694937951830703397625997460995)
def q11EdgeS001G005082E2LogH1 : Rat := ((646839442913724233288487280465227878918175886713979769911662786039722618664041971291452102495285649 : Rat) / 1896838951720925085714201353098064660598257337275508253337536567080519502571756279489918258251670355)
def q11EdgeS001G005082E2LogH2 : Rat := ((114775755103715233910335746597485689464172051322201601094005526853632055584 : Rat) / 558530746877707335673186706771597991208551696582691646716072261756061733795)
def q11EdgeS001G005082E2LogH3 : Rat := ((4839578849650495523059428366007410174650831958965 : Rat) / 32892259506242637008928260599060967246237123548311)
def q11EdgeS001G005082E2LogH4 : Rat := ((475296765698468297106708 : Rat) / 4150816641214622290780451)
def q11EdgeS001G005082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082E2LogP1 : Rat := ((126854250071592383179921 : Rat) / 3396122706448327328820369)
def q11EdgeS001G005082E2LogP2 : Rat := ((16092000761226096153128456357880635315857566241 : Rat) / 11533649437253911678455364106164235268161069296161)
def q11EdgeS001G005082E2LogP3 : Rat := ((2041338688716830192562274579286839124255825180509816892437951478646961 : Rat) / 39169688742072981982275431383982196786054274825279673925542730045230303409)
def q11EdgeS001G005082E2LogP4 : Rat := ((258952488499301258057455703954000430085593769427662447906882274885945643533288221687702870081 : Rat) / 133025069341467473543593341645838300873124540536204474909385681327724744336201089730461799929337921)
def q11EdgeS001G005082E2LogP5 : Rat := ((32849223732751512396971061815820745472150334309379312387100638173411989600582695004798151553580374649311381110843601 : Rat) / 451769458517420928265856103517147088181831811123984145617380550561279685066273567568441127621544839804414101277236108912849)
def q11EdgeS001G005082E2LogP6 : Rat := ((4167063642052147754121567420923163960720871228217567551931245653981336293444582834887807821597908412531667696128957542179483536735274535521 : Rat) / 1534264516150878905623010942818458716538969332445065411726454145782917865018393063976658507962892653481332001061665285718667507834113486470197021281)
theorem q11EdgeS001G005082E2LogH6_exact : hsum (q11EdgeS001G005082E2LogY ^ 2) 6 0 = q11EdgeS001G005082E2LogH6 := by
  have hBridge1 : q11EdgeS001G005082E2LogY = N3.frac (-356166042839) (1842857212713) := rfl
  have hInt2 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-356166042839 : Int) * (-356166042839 : Int) * (3396122706448327328820369 : Int) = (126854250071592383179921 : Int) * 1842857212713 * 1842857212713 := rfl
  have hBridge6 : (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) = N3.frac (126854250071592383179921) (3396122706448327328820369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E2LogY ^ 2) = (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) := pow_two q11EdgeS001G005082E2LogY
  have hBridge8 : (q11EdgeS001G005082E2LogY ^ 2) = N3.frac (126854250071592383179921) (3396122706448327328820369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G005082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G005082E2LogH5_exact : hsum (q11EdgeS001G005082E2LogY ^ 2) 5 1 = q11EdgeS001G005082E2LogH5 := by
  have hBridge1 : q11EdgeS001G005082E2LogY = N3.frac (-356166042839) (1842857212713) := rfl
  have hInt2 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-356166042839 : Int) * (-356166042839 : Int) * (3396122706448327328820369 : Int) = (126854250071592383179921 : Int) * 1842857212713 * 1842857212713 := rfl
  have hBridge6 : (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) = N3.frac (126854250071592383179921) (3396122706448327328820369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E2LogY ^ 2) = (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) := pow_two q11EdgeS001G005082E2LogY
  have hBridge8 : (q11EdgeS001G005082E2LogY ^ 2) = N3.frac (126854250071592383179921) (3396122706448327328820369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126854250071592383179921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3396122706448327328820369 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G005082E2LogY ^ 2) * q11EdgeS001G005082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082E2LogY ^ 2) * q11EdgeS001G005082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082E2LogY ^ 2) * q11EdgeS001G005082E2LogH6)) = q11EdgeS001G005082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082E2LogY ^ 2) 5 0 q11EdgeS001G005082E2LogH6 q11EdgeS001G005082E2LogH5 q11EdgeS001G005082E2LogH6_exact hBridge32
theorem q11EdgeS001G005082E2LogH4_exact : hsum (q11EdgeS001G005082E2LogY ^ 2) 4 2 = q11EdgeS001G005082E2LogH4 := by
  have hBridge1 : q11EdgeS001G005082E2LogY = N3.frac (-356166042839) (1842857212713) := rfl
  have hInt2 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-356166042839 : Int) * (-356166042839 : Int) * (3396122706448327328820369 : Int) = (126854250071592383179921 : Int) * 1842857212713 * 1842857212713 := rfl
  have hBridge6 : (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) = N3.frac (126854250071592383179921) (3396122706448327328820369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E2LogY ^ 2) = (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) := pow_two q11EdgeS001G005082E2LogY
  have hBridge8 : (q11EdgeS001G005082E2LogY ^ 2) = N3.frac (126854250071592383179921) (3396122706448327328820369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082E2LogH4 = N3.frac (475296765698468297106708) (4150816641214622290780451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37357349770931600617024059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126854250071592383179921 : Int) * (1 : Int) * (37357349770931600617024059 : Int) = (126854250071592383179921 : Int) * 3396122706448327328820369 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G005082E2LogY ^ 2) * q11EdgeS001G005082E2LogH5) = N3.frac (126854250071592383179921) (37357349770931600617024059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37357349770931600617024059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4150816641214622290780451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37357349770931600617024059 + (126854250071592383179921 : Int) * 9) * (4150816641214622290780451 : Int) = (475296765698468297106708 : Int) * 9 * 37357349770931600617024059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082E2LogY ^ 2) * q11EdgeS001G005082E2LogH5)) = N3.frac (475296765698468297106708) (4150816641214622290780451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4150816641214622290780451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4150816641214622290780451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (475296765698468297106708 : Int) * 4150816641214622290780451 = (475296765698468297106708 : Int) * 4150816641214622290780451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082E2LogY ^ 2) * q11EdgeS001G005082E2LogH5)) = q11EdgeS001G005082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082E2LogY ^ 2) 4 1 q11EdgeS001G005082E2LogH5 q11EdgeS001G005082E2LogH4 q11EdgeS001G005082E2LogH5_exact hBridge32
theorem q11EdgeS001G005082E2LogH3_exact : hsum (q11EdgeS001G005082E2LogY ^ 2) 3 3 = q11EdgeS001G005082E2LogH3 := by
  have hBridge1 : q11EdgeS001G005082E2LogY = N3.frac (-356166042839) (1842857212713) := rfl
  have hInt2 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-356166042839 : Int) * (-356166042839 : Int) * (3396122706448327328820369 : Int) = (126854250071592383179921 : Int) * 1842857212713 * 1842857212713 := rfl
  have hBridge6 : (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) = N3.frac (126854250071592383179921) (3396122706448327328820369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E2LogY ^ 2) = (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) := pow_two q11EdgeS001G005082E2LogY
  have hBridge8 : (q11EdgeS001G005082E2LogY ^ 2) = N3.frac (126854250071592383179921) (3396122706448327328820369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082E2LogH3 = N3.frac (4839578849650495523059428366007410174650831958965) (32892259506242637008928260599060967246237123548311) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082E2LogH4 = N3.frac (475296765698468297106708) (4150816641214622290780451) := rfl
  have hInt19 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4150816641214622290780451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4698894215177519572704037228437281035176731935473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126854250071592383179921 : Int) * (475296765698468297106708 : Int) * (4698894215177519572704037228437281035176731935473 : Int) = (20097804924710850050770162510018448496300003356 : Int) * 3396122706448327328820369 * 4150816641214622290780451 := rfl
  have hBridge23 : ((q11EdgeS001G005082E2LogY ^ 2) * q11EdgeS001G005082E2LogH4) = N3.frac (20097804924710850050770162510018448496300003356) (4698894215177519572704037228437281035176731935473) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4698894215177519572704037228437281035176731935473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32892259506242637008928260599060967246237123548311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4698894215177519572704037228437281035176731935473 + (20097804924710850050770162510018448496300003356 : Int) * 7) * (32892259506242637008928260599060967246237123548311 : Int) = (4839578849650495523059428366007410174650831958965 : Int) * 7 * 4698894215177519572704037228437281035176731935473 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082E2LogY ^ 2) * q11EdgeS001G005082E2LogH4)) = N3.frac (4839578849650495523059428366007410174650831958965) (32892259506242637008928260599060967246237123548311) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32892259506242637008928260599060967246237123548311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32892259506242637008928260599060967246237123548311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4839578849650495523059428366007410174650831958965 : Int) * 32892259506242637008928260599060967246237123548311 = (4839578849650495523059428366007410174650831958965 : Int) * 32892259506242637008928260599060967246237123548311 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082E2LogY ^ 2) * q11EdgeS001G005082E2LogH4)) = q11EdgeS001G005082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082E2LogY ^ 2) 3 2 q11EdgeS001G005082E2LogH4 q11EdgeS001G005082E2LogH3 q11EdgeS001G005082E2LogH4_exact hBridge32
theorem q11EdgeS001G005082E2LogH2_exact : hsum (q11EdgeS001G005082E2LogY ^ 2) 2 4 = q11EdgeS001G005082E2LogH2 := by
  have hBridge1 : q11EdgeS001G005082E2LogY = N3.frac (-356166042839) (1842857212713) := rfl
  have hInt2 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-356166042839 : Int) * (-356166042839 : Int) * (3396122706448327328820369 : Int) = (126854250071592383179921 : Int) * 1842857212713 * 1842857212713 := rfl
  have hBridge6 : (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) = N3.frac (126854250071592383179921) (3396122706448327328820369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E2LogY ^ 2) = (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) := pow_two q11EdgeS001G005082E2LogY
  have hBridge8 : (q11EdgeS001G005082E2LogY ^ 2) = N3.frac (126854250071592383179921) (3396122706448327328820369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082E2LogH2 = N3.frac (114775755103715233910335746597485689464172051322201601094005526853632055584) (558530746877707335673186706771597991208551696582691646716072261756061733795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082E2LogH3 = N3.frac (4839578849650495523059428366007410174650831958965) (32892259506242637008928260599060967246237123548311) := rfl
  have hInt19 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32892259506242637008928260599060967246237123548311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (111706149375541467134637341354319598241710339316538329343214452351212346759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126854250071592383179921 : Int) * (4839578849650495523059428366007410174650831958965 : Int) * (111706149375541467134637341354319598241710339316538329343214452351212346759 : Int) = (613921145634753355139681048633218244492342401132654350158214900483941765 : Int) * 3396122706448327328820369 * 32892259506242637008928260599060967246237123548311 := rfl
  have hBridge23 : ((q11EdgeS001G005082E2LogY ^ 2) * q11EdgeS001G005082E2LogH3) = N3.frac (613921145634753355139681048633218244492342401132654350158214900483941765) (111706149375541467134637341354319598241710339316538329343214452351212346759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111706149375541467134637341354319598241710339316538329343214452351212346759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (558530746877707335673186706771597991208551696582691646716072261756061733795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 111706149375541467134637341354319598241710339316538329343214452351212346759 + (613921145634753355139681048633218244492342401132654350158214900483941765 : Int) * 5) * (558530746877707335673186706771597991208551696582691646716072261756061733795 : Int) = (114775755103715233910335746597485689464172051322201601094005526853632055584 : Int) * 5 * 111706149375541467134637341354319598241710339316538329343214452351212346759 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082E2LogY ^ 2) * q11EdgeS001G005082E2LogH3)) = N3.frac (114775755103715233910335746597485689464172051322201601094005526853632055584) (558530746877707335673186706771597991208551696582691646716072261756061733795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (558530746877707335673186706771597991208551696582691646716072261756061733795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (558530746877707335673186706771597991208551696582691646716072261756061733795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114775755103715233910335746597485689464172051322201601094005526853632055584 : Int) * 558530746877707335673186706771597991208551696582691646716072261756061733795 = (114775755103715233910335746597485689464172051322201601094005526853632055584 : Int) * 558530746877707335673186706771597991208551696582691646716072261756061733795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082E2LogY ^ 2) * q11EdgeS001G005082E2LogH3)) = q11EdgeS001G005082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082E2LogY ^ 2) 2 3 q11EdgeS001G005082E2LogH3 q11EdgeS001G005082E2LogH2 q11EdgeS001G005082E2LogH3_exact hBridge32
theorem q11EdgeS001G005082E2LogH1_exact : hsum (q11EdgeS001G005082E2LogY ^ 2) 1 5 = q11EdgeS001G005082E2LogH1 := by
  have hBridge1 : q11EdgeS001G005082E2LogY = N3.frac (-356166042839) (1842857212713) := rfl
  have hInt2 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-356166042839 : Int) * (-356166042839 : Int) * (3396122706448327328820369 : Int) = (126854250071592383179921 : Int) * 1842857212713 * 1842857212713 := rfl
  have hBridge6 : (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) = N3.frac (126854250071592383179921) (3396122706448327328820369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E2LogY ^ 2) = (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) := pow_two q11EdgeS001G005082E2LogY
  have hBridge8 : (q11EdgeS001G005082E2LogY ^ 2) = N3.frac (126854250071592383179921) (3396122706448327328820369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082E2LogH1 = N3.frac (646839442913724233288487280465227878918175886713979769911662786039722618664041971291452102495285649) (1896838951720925085714201353098064660598257337275508253337536567080519502571756279489918258251670355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082E2LogH2 = N3.frac (114775755103715233910335746597485689464172051322201601094005526853632055584) (558530746877707335673186706771597991208551696582691646716072261756061733795) := rfl
  have hInt19 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (558530746877707335673186706771597991208551696582691646716072261756061733795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1896838951720925085714201353098064660598257337275508253337536567080519502571756279489918258251670355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126854250071592383179921 : Int) * (114775755103715233910335746597485689464172051322201601094005526853632055584 : Int) * (1896838951720925085714201353098064660598257337275508253337536567080519502571756279489918258251670355 : Int) = (14559792340082538050420162765872992052090107622143685465817263679549451140123211461479349744728864 : Int) * 3396122706448327328820369 * 558530746877707335673186706771597991208551696582691646716072261756061733795 := rfl
  have hBridge23 : ((q11EdgeS001G005082E2LogY ^ 2) * q11EdgeS001G005082E2LogH2) = N3.frac (14559792340082538050420162765872992052090107622143685465817263679549451140123211461479349744728864) (1896838951720925085714201353098064660598257337275508253337536567080519502571756279489918258251670355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1896838951720925085714201353098064660598257337275508253337536567080519502571756279489918258251670355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1896838951720925085714201353098064660598257337275508253337536567080519502571756279489918258251670355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1896838951720925085714201353098064660598257337275508253337536567080519502571756279489918258251670355 + (14559792340082538050420162765872992052090107622143685465817263679549451140123211461479349744728864 : Int) * 3) * (1896838951720925085714201353098064660598257337275508253337536567080519502571756279489918258251670355 : Int) = (646839442913724233288487280465227878918175886713979769911662786039722618664041971291452102495285649 : Int) * 3 * 1896838951720925085714201353098064660598257337275508253337536567080519502571756279489918258251670355 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082E2LogY ^ 2) * q11EdgeS001G005082E2LogH2)) = N3.frac (646839442913724233288487280465227878918175886713979769911662786039722618664041971291452102495285649) (1896838951720925085714201353098064660598257337275508253337536567080519502571756279489918258251670355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1896838951720925085714201353098064660598257337275508253337536567080519502571756279489918258251670355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1896838951720925085714201353098064660598257337275508253337536567080519502571756279489918258251670355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (646839442913724233288487280465227878918175886713979769911662786039722618664041971291452102495285649 : Int) * 1896838951720925085714201353098064660598257337275508253337536567080519502571756279489918258251670355 = (646839442913724233288487280465227878918175886713979769911662786039722618664041971291452102495285649 : Int) * 1896838951720925085714201353098064660598257337275508253337536567080519502571756279489918258251670355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082E2LogY ^ 2) * q11EdgeS001G005082E2LogH2)) = q11EdgeS001G005082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082E2LogY ^ 2) 1 4 q11EdgeS001G005082E2LogH2 q11EdgeS001G005082E2LogH1 q11EdgeS001G005082E2LogH2_exact hBridge32
theorem q11EdgeS001G005082E2LogH0_exact : hsum (q11EdgeS001G005082E2LogY ^ 2) 0 6 = q11EdgeS001G005082E2LogH0 := by
  have hBridge1 : q11EdgeS001G005082E2LogY = N3.frac (-356166042839) (1842857212713) := rfl
  have hInt2 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-356166042839 : Int) * (-356166042839 : Int) * (3396122706448327328820369 : Int) = (126854250071592383179921 : Int) * 1842857212713 * 1842857212713 := rfl
  have hBridge6 : (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) = N3.frac (126854250071592383179921) (3396122706448327328820369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E2LogY ^ 2) = (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) := pow_two q11EdgeS001G005082E2LogY
  have hBridge8 : (q11EdgeS001G005082E2LogY ^ 2) = N3.frac (126854250071592383179921) (3396122706448327328820369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082E2LogH0 = N3.frac (6523952166862623278920068729535430336755087734204962365050608929982793769989472701805867482071083266556216053008291853714724) (6441897834415076199346466661263023294444638788249403557877463406151580694463530500512956819788694937951830703397625997460995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082E2LogH1 = N3.frac (646839442913724233288487280465227878918175886713979769911662786039722618664041971291452102495285649) (1896838951720925085714201353098064660598257337275508253337536567080519502571756279489918258251670355) := rfl
  have hInt19 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1896838951720925085714201353098064660598257337275508253337536567080519502571756279489918258251670355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6441897834415076199346466661263023294444638788249403557877463406151580694463530500512956819788694937951830703397625997460995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126854250071592383179921 : Int) * (646839442913724233288487280465227878918175886713979769911662786039722618664041971291452102495285649 : Int) * (6441897834415076199346466661263023294444638788249403557877463406151580694463530500512956819788694937951830703397625997460995 : Int) = (82054332447547079573602068272407042310448945955558807173145523831213075525942201292910662282388328604385349610665856253729 : Int) * 3396122706448327328820369 * 1896838951720925085714201353098064660598257337275508253337536567080519502571756279489918258251670355 := rfl
  have hBridge23 : ((q11EdgeS001G005082E2LogY ^ 2) * q11EdgeS001G005082E2LogH1) = N3.frac (82054332447547079573602068272407042310448945955558807173145523831213075525942201292910662282388328604385349610665856253729) (6441897834415076199346466661263023294444638788249403557877463406151580694463530500512956819788694937951830703397625997460995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6441897834415076199346466661263023294444638788249403557877463406151580694463530500512956819788694937951830703397625997460995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6441897834415076199346466661263023294444638788249403557877463406151580694463530500512956819788694937951830703397625997460995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6441897834415076199346466661263023294444638788249403557877463406151580694463530500512956819788694937951830703397625997460995 + (82054332447547079573602068272407042310448945955558807173145523831213075525942201292910662282388328604385349610665856253729 : Int) * 1) * (6441897834415076199346466661263023294444638788249403557877463406151580694463530500512956819788694937951830703397625997460995 : Int) = (6523952166862623278920068729535430336755087734204962365050608929982793769989472701805867482071083266556216053008291853714724 : Int) * 1 * 6441897834415076199346466661263023294444638788249403557877463406151580694463530500512956819788694937951830703397625997460995 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082E2LogY ^ 2) * q11EdgeS001G005082E2LogH1)) = N3.frac (6523952166862623278920068729535430336755087734204962365050608929982793769989472701805867482071083266556216053008291853714724) (6441897834415076199346466661263023294444638788249403557877463406151580694463530500512956819788694937951830703397625997460995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6441897834415076199346466661263023294444638788249403557877463406151580694463530500512956819788694937951830703397625997460995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6441897834415076199346466661263023294444638788249403557877463406151580694463530500512956819788694937951830703397625997460995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6523952166862623278920068729535430336755087734204962365050608929982793769989472701805867482071083266556216053008291853714724 : Int) * 6441897834415076199346466661263023294444638788249403557877463406151580694463530500512956819788694937951830703397625997460995 = (6523952166862623278920068729535430336755087734204962365050608929982793769989472701805867482071083266556216053008291853714724 : Int) * 6441897834415076199346466661263023294444638788249403557877463406151580694463530500512956819788694937951830703397625997460995 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082E2LogY ^ 2) * q11EdgeS001G005082E2LogH1)) = q11EdgeS001G005082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082E2LogY ^ 2) 0 5 q11EdgeS001G005082E2LogH1 q11EdgeS001G005082E2LogH0 q11EdgeS001G005082E2LogH1_exact hBridge32
theorem q11EdgeS001G005082E2LogP0_exact : (q11EdgeS001G005082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G005082E2LogP0 := by
  have hBridge1 : q11EdgeS001G005082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G005082E2LogP1_exact : (q11EdgeS001G005082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G005082E2LogP1 := by
  have hBridge1 : q11EdgeS001G005082E2LogP1 = N3.frac (126854250071592383179921) (3396122706448327328820369) := rfl
  have hBridge2 : q11EdgeS001G005082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082E2LogY = N3.frac (-356166042839) (1842857212713) := rfl
  have hInt4 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-356166042839 : Int) * (-356166042839 : Int) * (3396122706448327328820369 : Int) = (126854250071592383179921 : Int) * 1842857212713 * 1842857212713 := rfl
  have hBridge8 : (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) = N3.frac (126854250071592383179921) (3396122706448327328820369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082E2LogY ^ 2) = (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) := pow_two q11EdgeS001G005082E2LogY
  have hBridge10 : (q11EdgeS001G005082E2LogY ^ 2) = N3.frac (126854250071592383179921) (3396122706448327328820369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (126854250071592383179921 : Int) * (3396122706448327328820369 : Int) = (126854250071592383179921 : Int) * 1 * 3396122706448327328820369 := rfl
  have hBridge15 : (q11EdgeS001G005082E2LogP0 * (q11EdgeS001G005082E2LogY ^ 2)) = N3.frac (126854250071592383179921) (3396122706448327328820369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (126854250071592383179921 : Int) * 3396122706448327328820369 = (126854250071592383179921 : Int) * 3396122706448327328820369 := rfl
  have hBridge19 : (q11EdgeS001G005082E2LogP0 * (q11EdgeS001G005082E2LogY ^ 2)) = q11EdgeS001G005082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082E2LogY ^ 2) 0 q11EdgeS001G005082E2LogP0 q11EdgeS001G005082E2LogP1 q11EdgeS001G005082E2LogP0_exact hBridge19
theorem q11EdgeS001G005082E2LogP2_exact : (q11EdgeS001G005082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G005082E2LogP2 := by
  have hBridge1 : q11EdgeS001G005082E2LogP2 = N3.frac (16092000761226096153128456357880635315857566241) (11533649437253911678455364106164235268161069296161) := rfl
  have hBridge2 : q11EdgeS001G005082E2LogP1 = N3.frac (126854250071592383179921) (3396122706448327328820369) := rfl
  have hBridge3 : q11EdgeS001G005082E2LogY = N3.frac (-356166042839) (1842857212713) := rfl
  have hInt4 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-356166042839 : Int) * (-356166042839 : Int) * (3396122706448327328820369 : Int) = (126854250071592383179921 : Int) * 1842857212713 * 1842857212713 := rfl
  have hBridge8 : (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) = N3.frac (126854250071592383179921) (3396122706448327328820369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082E2LogY ^ 2) = (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) := pow_two q11EdgeS001G005082E2LogY
  have hBridge10 : (q11EdgeS001G005082E2LogY ^ 2) = N3.frac (126854250071592383179921) (3396122706448327328820369) := hBridge9.trans hBridge8
  have hInt11 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11533649437253911678455364106164235268161069296161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126854250071592383179921 : Int) * (126854250071592383179921 : Int) * (11533649437253911678455364106164235268161069296161 : Int) = (16092000761226096153128456357880635315857566241 : Int) * 3396122706448327328820369 * 3396122706448327328820369 := rfl
  have hBridge15 : (q11EdgeS001G005082E2LogP1 * (q11EdgeS001G005082E2LogY ^ 2)) = N3.frac (16092000761226096153128456357880635315857566241) (11533649437253911678455364106164235268161069296161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11533649437253911678455364106164235268161069296161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11533649437253911678455364106164235268161069296161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16092000761226096153128456357880635315857566241 : Int) * 11533649437253911678455364106164235268161069296161 = (16092000761226096153128456357880635315857566241 : Int) * 11533649437253911678455364106164235268161069296161 := rfl
  have hBridge19 : (q11EdgeS001G005082E2LogP1 * (q11EdgeS001G005082E2LogY ^ 2)) = q11EdgeS001G005082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082E2LogY ^ 2) 1 q11EdgeS001G005082E2LogP1 q11EdgeS001G005082E2LogP2 q11EdgeS001G005082E2LogP1_exact hBridge19
theorem q11EdgeS001G005082E2LogP3_exact : (q11EdgeS001G005082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G005082E2LogP3 := by
  have hBridge1 : q11EdgeS001G005082E2LogP3 = N3.frac (2041338688716830192562274579286839124255825180509816892437951478646961) (39169688742072981982275431383982196786054274825279673925542730045230303409) := rfl
  have hBridge2 : q11EdgeS001G005082E2LogP2 = N3.frac (16092000761226096153128456357880635315857566241) (11533649437253911678455364106164235268161069296161) := rfl
  have hBridge3 : q11EdgeS001G005082E2LogY = N3.frac (-356166042839) (1842857212713) := rfl
  have hInt4 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-356166042839 : Int) * (-356166042839 : Int) * (3396122706448327328820369 : Int) = (126854250071592383179921 : Int) * 1842857212713 * 1842857212713 := rfl
  have hBridge8 : (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) = N3.frac (126854250071592383179921) (3396122706448327328820369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082E2LogY ^ 2) = (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) := pow_two q11EdgeS001G005082E2LogY
  have hBridge10 : (q11EdgeS001G005082E2LogY ^ 2) = N3.frac (126854250071592383179921) (3396122706448327328820369) := hBridge9.trans hBridge8
  have hInt11 : (11533649437253911678455364106164235268161069296161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39169688742072981982275431383982196786054274825279673925542730045230303409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16092000761226096153128456357880635315857566241 : Int) * (126854250071592383179921 : Int) * (39169688742072981982275431383982196786054274825279673925542730045230303409 : Int) = (2041338688716830192562274579286839124255825180509816892437951478646961 : Int) * 11533649437253911678455364106164235268161069296161 * 3396122706448327328820369 := rfl
  have hBridge15 : (q11EdgeS001G005082E2LogP2 * (q11EdgeS001G005082E2LogY ^ 2)) = N3.frac (2041338688716830192562274579286839124255825180509816892437951478646961) (39169688742072981982275431383982196786054274825279673925542730045230303409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39169688742072981982275431383982196786054274825279673925542730045230303409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39169688742072981982275431383982196786054274825279673925542730045230303409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2041338688716830192562274579286839124255825180509816892437951478646961 : Int) * 39169688742072981982275431383982196786054274825279673925542730045230303409 = (2041338688716830192562274579286839124255825180509816892437951478646961 : Int) * 39169688742072981982275431383982196786054274825279673925542730045230303409 := rfl
  have hBridge19 : (q11EdgeS001G005082E2LogP2 * (q11EdgeS001G005082E2LogY ^ 2)) = q11EdgeS001G005082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082E2LogY ^ 2) 2 q11EdgeS001G005082E2LogP2 q11EdgeS001G005082E2LogP3 q11EdgeS001G005082E2LogP2_exact hBridge19
theorem q11EdgeS001G005082E2LogP4_exact : (q11EdgeS001G005082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G005082E2LogP4 := by
  have hBridge1 : q11EdgeS001G005082E2LogP4 = N3.frac (258952488499301258057455703954000430085593769427662447906882274885945643533288221687702870081) (133025069341467473543593341645838300873124540536204474909385681327724744336201089730461799929337921) := rfl
  have hBridge2 : q11EdgeS001G005082E2LogP3 = N3.frac (2041338688716830192562274579286839124255825180509816892437951478646961) (39169688742072981982275431383982196786054274825279673925542730045230303409) := rfl
  have hBridge3 : q11EdgeS001G005082E2LogY = N3.frac (-356166042839) (1842857212713) := rfl
  have hInt4 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-356166042839 : Int) * (-356166042839 : Int) * (3396122706448327328820369 : Int) = (126854250071592383179921 : Int) * 1842857212713 * 1842857212713 := rfl
  have hBridge8 : (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) = N3.frac (126854250071592383179921) (3396122706448327328820369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082E2LogY ^ 2) = (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) := pow_two q11EdgeS001G005082E2LogY
  have hBridge10 : (q11EdgeS001G005082E2LogY ^ 2) = N3.frac (126854250071592383179921) (3396122706448327328820369) := hBridge9.trans hBridge8
  have hInt11 : (39169688742072981982275431383982196786054274825279673925542730045230303409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (133025069341467473543593341645838300873124540536204474909385681327724744336201089730461799929337921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2041338688716830192562274579286839124255825180509816892437951478646961 : Int) * (126854250071592383179921 : Int) * (133025069341467473543593341645838300873124540536204474909385681327724744336201089730461799929337921 : Int) = (258952488499301258057455703954000430085593769427662447906882274885945643533288221687702870081 : Int) * 39169688742072981982275431383982196786054274825279673925542730045230303409 * 3396122706448327328820369 := rfl
  have hBridge15 : (q11EdgeS001G005082E2LogP3 * (q11EdgeS001G005082E2LogY ^ 2)) = N3.frac (258952488499301258057455703954000430085593769427662447906882274885945643533288221687702870081) (133025069341467473543593341645838300873124540536204474909385681327724744336201089730461799929337921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133025069341467473543593341645838300873124540536204474909385681327724744336201089730461799929337921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133025069341467473543593341645838300873124540536204474909385681327724744336201089730461799929337921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (258952488499301258057455703954000430085593769427662447906882274885945643533288221687702870081 : Int) * 133025069341467473543593341645838300873124540536204474909385681327724744336201089730461799929337921 = (258952488499301258057455703954000430085593769427662447906882274885945643533288221687702870081 : Int) * 133025069341467473543593341645838300873124540536204474909385681327724744336201089730461799929337921 := rfl
  have hBridge19 : (q11EdgeS001G005082E2LogP3 * (q11EdgeS001G005082E2LogY ^ 2)) = q11EdgeS001G005082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082E2LogY ^ 2) 3 q11EdgeS001G005082E2LogP3 q11EdgeS001G005082E2LogP4 q11EdgeS001G005082E2LogP3_exact hBridge19
theorem q11EdgeS001G005082E2LogP5_exact : (q11EdgeS001G005082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G005082E2LogP5 := by
  have hBridge1 : q11EdgeS001G005082E2LogP5 = N3.frac (32849223732751512396971061815820745472150334309379312387100638173411989600582695004798151553580374649311381110843601) (451769458517420928265856103517147088181831811123984145617380550561279685066273567568441127621544839804414101277236108912849) := rfl
  have hBridge2 : q11EdgeS001G005082E2LogP4 = N3.frac (258952488499301258057455703954000430085593769427662447906882274885945643533288221687702870081) (133025069341467473543593341645838300873124540536204474909385681327724744336201089730461799929337921) := rfl
  have hBridge3 : q11EdgeS001G005082E2LogY = N3.frac (-356166042839) (1842857212713) := rfl
  have hInt4 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-356166042839 : Int) * (-356166042839 : Int) * (3396122706448327328820369 : Int) = (126854250071592383179921 : Int) * 1842857212713 * 1842857212713 := rfl
  have hBridge8 : (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) = N3.frac (126854250071592383179921) (3396122706448327328820369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082E2LogY ^ 2) = (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) := pow_two q11EdgeS001G005082E2LogY
  have hBridge10 : (q11EdgeS001G005082E2LogY ^ 2) = N3.frac (126854250071592383179921) (3396122706448327328820369) := hBridge9.trans hBridge8
  have hInt11 : (133025069341467473543593341645838300873124540536204474909385681327724744336201089730461799929337921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (451769458517420928265856103517147088181831811123984145617380550561279685066273567568441127621544839804414101277236108912849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (258952488499301258057455703954000430085593769427662447906882274885945643533288221687702870081 : Int) * (126854250071592383179921 : Int) * (451769458517420928265856103517147088181831811123984145617380550561279685066273567568441127621544839804414101277236108912849 : Int) = (32849223732751512396971061815820745472150334309379312387100638173411989600582695004798151553580374649311381110843601 : Int) * 133025069341467473543593341645838300873124540536204474909385681327724744336201089730461799929337921 * 3396122706448327328820369 := rfl
  have hBridge15 : (q11EdgeS001G005082E2LogP4 * (q11EdgeS001G005082E2LogY ^ 2)) = N3.frac (32849223732751512396971061815820745472150334309379312387100638173411989600582695004798151553580374649311381110843601) (451769458517420928265856103517147088181831811123984145617380550561279685066273567568441127621544839804414101277236108912849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (451769458517420928265856103517147088181831811123984145617380550561279685066273567568441127621544839804414101277236108912849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (451769458517420928265856103517147088181831811123984145617380550561279685066273567568441127621544839804414101277236108912849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32849223732751512396971061815820745472150334309379312387100638173411989600582695004798151553580374649311381110843601 : Int) * 451769458517420928265856103517147088181831811123984145617380550561279685066273567568441127621544839804414101277236108912849 = (32849223732751512396971061815820745472150334309379312387100638173411989600582695004798151553580374649311381110843601 : Int) * 451769458517420928265856103517147088181831811123984145617380550561279685066273567568441127621544839804414101277236108912849 := rfl
  have hBridge19 : (q11EdgeS001G005082E2LogP4 * (q11EdgeS001G005082E2LogY ^ 2)) = q11EdgeS001G005082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082E2LogY ^ 2) 4 q11EdgeS001G005082E2LogP4 q11EdgeS001G005082E2LogP5 q11EdgeS001G005082E2LogP4_exact hBridge19
theorem q11EdgeS001G005082E2LogP6_exact : (q11EdgeS001G005082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G005082E2LogP6 := by
  have hBridge1 : q11EdgeS001G005082E2LogP6 = N3.frac (4167063642052147754121567420923163960720871228217567551931245653981336293444582834887807821597908412531667696128957542179483536735274535521) (1534264516150878905623010942818458716538969332445065411726454145782917865018393063976658507962892653481332001061665285718667507834113486470197021281) := rfl
  have hBridge2 : q11EdgeS001G005082E2LogP5 = N3.frac (32849223732751512396971061815820745472150334309379312387100638173411989600582695004798151553580374649311381110843601) (451769458517420928265856103517147088181831811123984145617380550561279685066273567568441127621544839804414101277236108912849) := rfl
  have hBridge3 : q11EdgeS001G005082E2LogY = N3.frac (-356166042839) (1842857212713) := rfl
  have hInt4 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-356166042839 : Int) * (-356166042839 : Int) * (3396122706448327328820369 : Int) = (126854250071592383179921 : Int) * 1842857212713 * 1842857212713 := rfl
  have hBridge8 : (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) = N3.frac (126854250071592383179921) (3396122706448327328820369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082E2LogY ^ 2) = (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) := pow_two q11EdgeS001G005082E2LogY
  have hBridge10 : (q11EdgeS001G005082E2LogY ^ 2) = N3.frac (126854250071592383179921) (3396122706448327328820369) := hBridge9.trans hBridge8
  have hInt11 : (451769458517420928265856103517147088181831811123984145617380550561279685066273567568441127621544839804414101277236108912849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1534264516150878905623010942818458716538969332445065411726454145782917865018393063976658507962892653481332001061665285718667507834113486470197021281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32849223732751512396971061815820745472150334309379312387100638173411989600582695004798151553580374649311381110843601 : Int) * (126854250071592383179921 : Int) * (1534264516150878905623010942818458716538969332445065411726454145782917865018393063976658507962892653481332001061665285718667507834113486470197021281 : Int) = (4167063642052147754121567420923163960720871228217567551931245653981336293444582834887807821597908412531667696128957542179483536735274535521 : Int) * 451769458517420928265856103517147088181831811123984145617380550561279685066273567568441127621544839804414101277236108912849 * 3396122706448327328820369 := rfl
  have hBridge15 : (q11EdgeS001G005082E2LogP5 * (q11EdgeS001G005082E2LogY ^ 2)) = N3.frac (4167063642052147754121567420923163960720871228217567551931245653981336293444582834887807821597908412531667696128957542179483536735274535521) (1534264516150878905623010942818458716538969332445065411726454145782917865018393063976658507962892653481332001061665285718667507834113486470197021281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1534264516150878905623010942818458716538969332445065411726454145782917865018393063976658507962892653481332001061665285718667507834113486470197021281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1534264516150878905623010942818458716538969332445065411726454145782917865018393063976658507962892653481332001061665285718667507834113486470197021281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4167063642052147754121567420923163960720871228217567551931245653981336293444582834887807821597908412531667696128957542179483536735274535521 : Int) * 1534264516150878905623010942818458716538969332445065411726454145782917865018393063976658507962892653481332001061665285718667507834113486470197021281 = (4167063642052147754121567420923163960720871228217567551931245653981336293444582834887807821597908412531667696128957542179483536735274535521 : Int) * 1534264516150878905623010942818458716538969332445065411726454145782917865018393063976658507962892653481332001061665285718667507834113486470197021281 := rfl
  have hBridge19 : (q11EdgeS001G005082E2LogP5 * (q11EdgeS001G005082E2LogY ^ 2)) = q11EdgeS001G005082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082E2LogY ^ 2) 5 q11EdgeS001G005082E2LogP5 q11EdgeS001G005082E2LogP6 q11EdgeS001G005082E2LogP5_exact hBridge19
def q11EdgeS001G005082E2LogPositive : QI := ⟨((-977330976467 : Rat) / 549755813888), ((-1954661950533 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G005082E2LogPositive_exact : logPos q11EdgeS001G005082E2LogArgument q11EdgeS001G005082E2LogK = q11EdgeS001G005082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G005082E2LogArgument q11EdgeS001G005082E2LogK q11EdgeS001G005082E2LogDown q11EdgeS001G005082E2LogUp q11EdgeS001G005082E2LogY q11EdgeS001G005082E2LogH0 q11EdgeS001G005082E2LogP6 q11EdgeS001G005082E2LogPositive
    q11EdgeS001G005082E2LogDown_exact q11EdgeS001G005082E2LogUp_exact q11EdgeS001G005082E2LogY_exact q11EdgeS001G005082E2LogH0_exact q11EdgeS001G005082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082E2LogDown = N3.frac (743345584937) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G005082E2LogUp = N3.frac (371672792469) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G005082E2LogY = N3.frac (-356166042839) (1842857212713) := rfl
  have hBridge7 : q11EdgeS001G005082E2LogH0 = N3.frac (6523952166862623278920068729535430336755087734204962365050608929982793769989472701805867482071083266556216053008291853714724) (6441897834415076199346466661263023294444638788249403557877463406151580694463530500512956819788694937951830703397625997460995) := rfl
  have hBridge8 : q11EdgeS001G005082E2LogP6 = N3.frac (4167063642052147754121567420923163960720871228217567551931245653981336293444582834887807821597908412531667696128957542179483536735274535521) (1534264516150878905623010942818458716538969332445065411726454145782917865018393063976658507962892653481332001061665285718667507834113486470197021281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (743345584937 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 743345584936 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G005082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1842857212713 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842857212712 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-356166042839 : Int) * 1 < (0 : Int) * 1842857212713 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356166042838 rfl
  have hBridge16 : q11EdgeS001G005082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G005082E2LogY) = N3.frac (356166042839) (1842857212713) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-356166042839) (1842857212713))
  have hInt18 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6441897834415076199346466661263023294444638788249403557877463406151580694463530500512956819788694937951830703397625997460995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11871497887712078131433135103560154236571837734599381657354767587059157056578162689004769421657918994981763211119003264622195660635629435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-356166042839 : Int) * (6523952166862623278920068729535430336755087734204962365050608929982793769989472701805867482071083266556216053008291853714724 : Int) * (11871497887712078131433135103560154236571837734599381657354767587059157056578162689004769421657918994981763211119003264622195660635629435 : Int) = (-2323610226942379958987763844780540385889012774192048071316997936559287677414972846890409670280886507159397302737490771192373109469061436 : Int) * 1842857212713 * 6441897834415076199346466661263023294444638788249403557877463406151580694463530500512956819788694937951830703397625997460995 := rfl
  have hBridge22 : (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogH0) = N3.frac (-2323610226942379958987763844780540385889012774192048071316997936559287677414972846890409670280886507159397302737490771192373109469061436) (11871497887712078131433135103560154236571837734599381657354767587059157056578162689004769421657918994981763211119003264622195660635629435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11871497887712078131433135103560154236571837734599381657354767587059157056578162689004769421657918994981763211119003264622195660635629435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11871497887712078131433135103560154236571837734599381657354767587059157056578162689004769421657918994981763211119003264622195660635629435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2323610226942379958987763844780540385889012774192048071316997936559287677414972846890409670280886507159397302737490771192373109469061436 : Int) * (11871497887712078131433135103560154236571837734599381657354767587059157056578162689004769421657918994981763211119003264622195660635629435 : Int) = (-4647220453884759917975527689561080771778025548384096142633995873118575354829945693780819340561773014318794605474981542384746218938122872 : Int) * 1 * 11871497887712078131433135103560154236571837734599381657354767587059157056578162689004769421657918994981763211119003264622195660635629435 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogH0)) = N3.frac (-4647220453884759917975527689561080771778025548384096142633995873118575354829945693780819340561773014318794605474981542384746218938122872) (11871497887712078131433135103560154236571837734599381657354767587059157056578162689004769421657918994981763211119003264622195660635629435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1534264516150878905623010942818458716538969332445065411726454145782917865018393063976658507962892653481332001061665285718667507834113486470197021281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2827430429798268271381609728837123054727664378235499521845177032304311379896008608358276785675933671027432047455071245273654368559572471253789919581858804745353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (356166042839 : Int) * (4167063642052147754121567420923163960720871228217567551931245653981336293444582834887807821597908412531667696128957542179483536735274535521 : Int) * (2827430429798268271381609728837123054727664378235499521845177032304311379896008608358276785675933671027432047455071245273654368559572471253789919581858804745353 : Int) = (1484166567647984618866419820854346360161530735190740710313520396778549193197448764843135024346039917090552441103578726436310082771751020420798313184119 : Int) * 1842857212713 * 1534264516150878905623010942818458716538969332445065411726454145782917865018393063976658507962892653481332001061665285718667507834113486470197021281 := rfl
  have hBridge32 : ((-q11EdgeS001G005082E2LogY) * q11EdgeS001G005082E2LogP6) = N3.frac (1484166567647984618866419820854346360161530735190740710313520396778549193197448764843135024346039917090552441103578726436310082771751020420798313184119) (2827430429798268271381609728837123054727664378235499521845177032304311379896008608358276785675933671027432047455071245273654368559572471253789919581858804745353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1842857212713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-356166042839 : Int) * (-356166042839 : Int) * (3396122706448327328820369 : Int) = (126854250071592383179921 : Int) * 1842857212713 * 1842857212713 := rfl
  have hBridge37 : (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) = N3.frac (126854250071592383179921) (3396122706448327328820369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G005082E2LogY ^ 2) = (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogY) := pow_two q11EdgeS001G005082E2LogY
  have hBridge39 : (q11EdgeS001G005082E2LogY ^ 2) = N3.frac (126854250071592383179921) (3396122706448327328820369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3396122706448327328820369 - (126854250071592383179921 : Int) * 1) * (3396122706448327328820369 : Int) = (3269268456376734945640448 : Int) * 1 * 3396122706448327328820369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G005082E2LogY ^ 2)) = N3.frac (3269268456376734945640448) (3396122706448327328820369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2827430429798268271381609728837123054727664378235499521845177032304311379896008608358276785675933671027432047455071245273654368559572471253789919581858804745353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3396122706448327328820369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2721818354557100387612704387746505397555128588401725000161785393309740117173867754274340266862972173443822705796713448399673851369883313542141150287902829182976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3269268456376734945640448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1484166567647984618866419820854346360161530735190740710313520396778549193197448764843135024346039917090552441103578726436310082771751020420798313184119 : Int) * 3396122706448327328820369 * (2721818354557100387612704387746505397555128588401725000161785393309740117173867754274340266862972173443822705796713448399673851369883313542141150287902829182976 : Int) = (1484166567647984618866419820854346360161530735190740710313520396778549193197448764843135024346039917090552441103578726436310082771751020420798313184119 : Int) * 2827430429798268271381609728837123054727664378235499521845177032304311379896008608358276785675933671027432047455071245273654368559572471253789919581858804745353 * (3269268456376734945640448 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G005082E2LogY) * q11EdgeS001G005082E2LogP6) / ((1 : Rat) - (q11EdgeS001G005082E2LogY ^ 2))) = N3.frac (1484166567647984618866419820854346360161530735190740710313520396778549193197448764843135024346039917090552441103578726436310082771751020420798313184119) (2721818354557100387612704387746505397555128588401725000161785393309740117173867754274340266862972173443822705796713448399673851369883313542141150287902829182976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2721818354557100387612704387746505397555128588401725000161785393309740117173867754274340266862972173443822705796713448399673851369883313542141150287902829182976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1360909177278550193806352193873252698777564294200862500080892696654870058586933877137170133431486086721911352898356724199836925684941656771070575143951414591488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1484166567647984618866419820854346360161530735190740710313520396778549193197448764843135024346039917090552441103578726436310082771751020420798313184119 : Int) * (1360909177278550193806352193873252698777564294200862500080892696654870058586933877137170133431486086721911352898356724199836925684941656771070575143951414591488 : Int) = (1484166567647984618866419820854346360161530735190740710313520396778549193197448764843135024346039917090552441103578726436310082771751020420798313184119 : Int) * 1 * 2721818354557100387612704387746505397555128588401725000161785393309740117173867754274340266862972173443822705796713448399673851369883313542141150287902829182976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G005082E2LogY) * q11EdgeS001G005082E2LogP6) / ((1 : Rat) - (q11EdgeS001G005082E2LogY ^ 2)))) = N3.frac (1484166567647984618866419820854346360161530735190740710313520396778549193197448764843135024346039917090552441103578726436310082771751020420798313184119) (1360909177278550193806352193873252698777564294200862500080892696654870058586933877137170133431486086721911352898356724199836925684941656771070575143951414591488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G005082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G005082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G005082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G005082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((371672792469 : Int) * 1099511627776 - (743345584937 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G005082E2LogUp - q11EdgeS001G005082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (743345584937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (743345584937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (743345584937 : Int) = (1 : Int) * 1099511627776 * (743345584937 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G005082E2LogUp - q11EdgeS001G005082E2LogDown) / q11EdgeS001G005082E2LogDown) = N3.frac (1) (743345584937) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11871497887712078131433135103560154236571837734599381657354767587059157056578162689004769421657918994981763211119003264622195660635629435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1360909177278550193806352193873252698777564294200862500080892696654870058586933877137170133431486086721911352898356724199836925684941656771070575143951414591488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (523950033252241824615445594641202289029362253267332062531143688212124972555969542697810501371122143387935870865867338816937216388702537856862171430421294617722880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4647220453884759917975527689561080771778025548384096142633995873118575354829945693780819340561773014318794605474981542384746218938122872 : Int) * 1360909177278550193806352193873252698777564294200862500080892696654870058586933877137170133431486086721911352898356724199836925684941656771070575143951414591488 - (1484166567647984618866419820854346360161530735190740710313520396778549193197448764843135024346039917090552441103578726436310082771751020420798313184119 : Int) * 11871497887712078131433135103560154236571837734599381657354767587059157056578162689004769421657918994981763211119003264622195660635629435) * (523950033252241824615445594641202289029362253267332062531143688212124972555969542697810501371122143387935870865867338816937216388702537856862171430421294617722880 : Int) = (-205105652307546079699067985987330828385065688664336356861014663972534579611090193368089808837726926973837922900889790521900783080768235750013246831678057497095671 : Int) * 11871497887712078131433135103560154236571837734599381657354767587059157056578162689004769421657918994981763211119003264622195660635629435 * 1360909177278550193806352193873252698777564294200862500080892696654870058586933877137170133431486086721911352898356724199836925684941656771070575143951414591488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082E2LogY) * q11EdgeS001G005082E2LogP6) / ((1 : Rat) - (q11EdgeS001G005082E2LogY ^ 2))))) = N3.frac (-205105652307546079699067985987330828385065688664336356861014663972534579611090193368089808837726926973837922900889790521900783080768235750013246831678057497095671) (523950033252241824615445594641202289029362253267332062531143688212124972555969542697810501371122143387935870865867338816937216388702537856862171430421294617722880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G005082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (523950033252241824615445594641202289029362253267332062531143688212124972555969542697810501371122143387935870865867338816937216388702537856862171430421294617722880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (49967768979286367856545028175468663123069978071912008526911133595669266944500879545002985131370748842996203505121930963224145544882062707601754324953202688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-205105652307546079699067985987330828385065688664336356861014663972534579611090193368089808837726926973837922900889790521900783080768235750013246831678057497095671 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 523950033252241824615445594641202289029362253267332062531143688212124972555969542697810501371122143387935870865867338816937216388702537856862171430421294617722880) * (49967768979286367856545028175468663123069978071912008526911133595669266944500879545002985131370748842996203505121930963224145544882062707601754324953202688000000000000000000000 : Int) = (-88830435649271784353024030435389416693895959053982028482539973234301439876107943410503190904150462011948596609343359648960940919123309619748219358698780536834380963572573865543 : Int) * 523950033252241824615445594641202289029362253267332062531143688212124972555969542697810501371122143387935870865867338816937216388702537856862171430421294617722880 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082E2LogY) * q11EdgeS001G005082E2LogP6) / ((1 : Rat) - (q11EdgeS001G005082E2LogY ^ 2))))) + ((q11EdgeS001G005082E2LogK : Rat) * L2.hi)) = N3.frac (-88830435649271784353024030435389416693895959053982028482539973234301439876107943410503190904150462011948596609343359648960940919123309619748219358698780536834380963572573865543) (49967768979286367856545028175468663123069978071912008526911133595669266944500879545002985131370748842996203505121930963224145544882062707601754324953202688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11871497887712078131433135103560154236571837734599381657354767587059157056578162689004769421657918994981763211119003264622195660635629435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1360909177278550193806352193873252698777564294200862500080892696654870058586933877137170133431486086721911352898356724199836925684941656771070575143951414591488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (523950033252241824615445594641202289029362253267332062531143688212124972555969542697810501371122143387935870865867338816937216388702537856862171430421294617722880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4647220453884759917975527689561080771778025548384096142633995873118575354829945693780819340561773014318794605474981542384746218938122872 : Int) * 1360909177278550193806352193873252698777564294200862500080892696654870058586933877137170133431486086721911352898356724199836925684941656771070575143951414591488 + (1484166567647984618866419820854346360161530735190740710313520396778549193197448764843135024346039917090552441103578726436310082771751020420798313184119 : Int) * 11871497887712078131433135103560154236571837734599381657354767587059157056578162689004769421657918994981763211119003264622195660635629435) * (523950033252241824615445594641202289029362253267332062531143688212124972555969542697810501371122143387935870865867338816937216388702537856862171430421294617722880 : Int) = (-205105651164737822610119829460187566327218991339957690764144317031123874091607314606054259908512958227387186741164410872145163724809472015764961107663356345324041 : Int) * 11871497887712078131433135103560154236571837734599381657354767587059157056578162689004769421657918994981763211119003264622195660635629435 * 1360909177278550193806352193873252698777564294200862500080892696654870058586933877137170133431486086721911352898356724199836925684941656771070575143951414591488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082E2LogY) * q11EdgeS001G005082E2LogP6) / ((1 : Rat) - (q11EdgeS001G005082E2LogY ^ 2))))) = N3.frac (-205105651164737822610119829460187566327218991339957690764144317031123874091607314606054259908512958227387186741164410872145163724809472015764961107663356345324041) (523950033252241824615445594641202289029362253267332062531143688212124972555969542697810501371122143387935870865867338816937216388702537856862171430421294617722880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (523950033252241824615445594641202289029362253267332062531143688212124972555969542697810501371122143387935870865867338816937216388702537856862171430421294617722880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (743345584937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (523950033252241824615445594641202289029362253267332062531143688212124972555969542697810501371122143387935870865867338816937216388702537856862171430421294617722880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-205105651164737822610119829460187566327218991339957690764144317031123874091607314606054259908512958227387186741164410872145163724809472015764961107663356345324041 : Int) * 743345584937 + (1 : Int) * 523950033252241824615445594641202289029362253267332062531143688212124972555969542697810501371122143387935870865867338816937216388702537856862171430421294617722880) * (523950033252241824615445594641202289029362253267332062531143688212124972555969542697810501371122143387935870865867338816937216388702537856862171430421294617722880 : Int) = (-205105651164032968711920316214673348429350400358018807673677745285452528363241389417377686508827757130038515715532500856185793131625175960842790298890800129249801 : Int) * 523950033252241824615445594641202289029362253267332062531143688212124972555969542697810501371122143387935870865867338816937216388702537856862171430421294617722880 * 743345584937 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082E2LogY) * q11EdgeS001G005082E2LogP6) / ((1 : Rat) - (q11EdgeS001G005082E2LogY ^ 2))))) + ((q11EdgeS001G005082E2LogUp - q11EdgeS001G005082E2LogDown) / q11EdgeS001G005082E2LogDown)) = N3.frac (-205105651164032968711920316214673348429350400358018807673677745285452528363241389417377686508827757130038515715532500856185793131625175960842790298890800129249801) (523950033252241824615445594641202289029362253267332062531143688212124972555969542697810501371122143387935870865867338816937216388702537856862171430421294617722880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G005082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (523950033252241824615445594641202289029362253267332062531143688212124972555969542697810501371122143387935870865867338816937216388702537856862171430421294617722880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (49967768979286367856545028175468663123069978071912008526911133595669266944500879545002985131370748842996203505121930963224145544882062707601754324953202688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-205105651164032968711920316214673348429350400358018807673677745285452528363241389417377686508827757130038515715532500856185793131625175960842790298890800129249801 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 523950033252241824615445594641202289029362253267332062531143688212124972555969542697810501371122143387935870865867338816937216388702537856862171430421294617722880) * (49967768979286367856545028175468663123069978071912008526911133595669266944500879545002985131370748842996203505121930963224145544882062707601754324953202688000000000000000000000 : Int) = (-88830435540217875910698860887434670103763610087803138848846693663376994211424497353456646612271655999871739215306157390613347450373806058079410329542604690395058077786436991417 : Int) * 523950033252241824615445594641202289029362253267332062531143688212124972555969542697810501371122143387935870865867338816937216388702537856862171430421294617722880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082E2LogY) * q11EdgeS001G005082E2LogP6) / ((1 : Rat) - (q11EdgeS001G005082E2LogY ^ 2))))) + ((q11EdgeS001G005082E2LogUp - q11EdgeS001G005082E2LogDown) / q11EdgeS001G005082E2LogDown)) + ((q11EdgeS001G005082E2LogK : Rat) * L2.lo)) = N3.frac (-88830435540217875910698860887434670103763610087803138848846693663376994211424497353456646612271655999871739215306157390613347450373806058079410329542604690395058077786436991417) (49967768979286367856545028175468663123069978071912008526911133595669266944500879545002985131370748842996203505121930963224145544882062707601754324953202688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (49967768979286367856545028175468663123069978071912008526911133595669266944500879545002985131370748842996203505121930963224145544882062707601754324953202688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1954661952934 : Int) * 49967768979286367856545028175468663123069978071912008526911133595669266944500879545002985131370748842996203505121930963224145544882062707601754324953202688000000000000000000000 ≤ (-88830435649271784353024030435389416693895959053982028482539973234301439876107943410503190904150462011948596609343359648960940919123309619748219358698780536834380963572573865543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24796545096329595310448345309416664955657287130655722944419254062219572550171851480360800672926671691417910243191966912792513873292653977097000963060947213011948786819511877632 rfl
  have hInt115 : (-88830435649271784353024030435389416693895959053982028482539973234301439876107943410503190904150462011948596609343359648960940919123309619748219358698780536834380963572573865543 : Int) * 1099511627776 < ((-1954661952934 : Int)+1) * 49967768979286367856545028175468663123069978071912008526911133595669266944500879545002985131370748842996203505121930963224145544882062707601754324953202688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25171223882956772546096682866051998167412690941256285582491879533449694394329028064642184458444077151578293261929964050431631671589408730504753361892255474988051213180488122367 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082E2LogY) * q11EdgeS001G005082E2LogP6) / ((1 : Rat) - (q11EdgeS001G005082E2LogY ^ 2))))) + ((q11EdgeS001G005082E2LogK : Rat) * L2.hi))) = N3.frac (-1954661952934) 1099511627776 := root129_rdn_cert (-1954661952934 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (49967768979286367856545028175468663123069978071912008526911133595669266944500879545002985131370748842996203505121930963224145544882062707601754324953202688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1954661950533 : Int)-1) * 49967768979286367856545028175468663123069978071912008526911133595669266944500879545002985131370748842996203505121930963224145544882062707601754324953202688000000000000000000000 < (-88830435540217875910698860887434670103763610087803138848846693663376994211424497353456646612271655999871739215306157390613347450373806058079410329542604690395058077786436991417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8191381564862523569290239086629680665531626492185454096682718342540955692395812832543741037090036236995189327263434011916054438723970387679769717169015778977036671834189201407 rfl
  have hInt119 : (-88830435540217875910698860887434670103763610087803138848846693663376994211424497353456646612271655999871739215306157390613347450373806058079410329542604690395058077786436991417 : Int) * 1099511627776 ≤ (-1954661950533 : Int) * 49967768979286367856545028175468663123069978071912008526911133595669266944500879545002985131370748842996203505121930963224145544882062707601754324953202688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41776387414423844287254789088838982457538351579726554430228415253128311252105066712459244094280712606001014177858496951308091106158092319921984607784186909022963328165810798592 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082E2LogY) * q11EdgeS001G005082E2LogP6) / ((1 : Rat) - (q11EdgeS001G005082E2LogY ^ 2))))) + ((q11EdgeS001G005082E2LogUp - q11EdgeS001G005082E2LogDown) / q11EdgeS001G005082E2LogDown)) + ((q11EdgeS001G005082E2LogK : Rat) * L2.lo))) = N3.frac (-1954661950533) 1099511627776 := root129_rup_cert (-1954661950533 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G005082E2LogPositive.lo = N3.frac (-977330976467) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G005082E2LogPositive.hi = N3.frac (-1954661950533) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1954661952934 : Int) * 549755813888 = (-977330976467 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082E2LogY) * q11EdgeS001G005082E2LogP6) / ((1 : Rat) - (q11EdgeS001G005082E2LogY ^ 2))))) + ((q11EdgeS001G005082E2LogK : Rat) * L2.hi))) = q11EdgeS001G005082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1954661950533 : Int) * 1099511627776 = (-1954661950533 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G005082E2LogY * q11EdgeS001G005082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082E2LogY) * q11EdgeS001G005082E2LogP6) / ((1 : Rat) - (q11EdgeS001G005082E2LogY ^ 2))))) + ((q11EdgeS001G005082E2LogUp - q11EdgeS001G005082E2LogDown) / q11EdgeS001G005082E2LogDown)) + ((q11EdgeS001G005082E2LogK : Rat) * L2.lo))) = q11EdgeS001G005082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G005082E2LogValue : QI := ⟨((-977330976467 : Rat) / 549755813888), ((-1954661950533 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G005082E2LogValue_exact : logI q11EdgeS001G005082E2LogArgument = q11EdgeS001G005082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G005082E2LogArgument q11EdgeS001G005082E2LogK q11EdgeS001G005082E2LogPositive q11EdgeS001G005082E2LogValue q11EdgeS001G005082E2LogK_exact q11EdgeS001G005082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082E2LogArgument = N3.frac (4235737174296898625040941260694317190924561) (25060980355371287241296828628707514025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25060980355371287241296828628707514025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25060980355371287241296828628707514024999999 rfl
  have hInt7 : (0 : Int) * 25060980355371287241296828628707514025000000 < (4235737174296898625040941260694317190924561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4235737174296898625040941260694317190924560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G005082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082E2LogPositive.lo = N3.frac (-977330976467) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G005082E2LogPositive.hi = N3.frac (-1954661950533) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G005082E2LogValue.lo = N3.frac (-977330976467) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G005082E2LogValue.hi = N3.frac (-1954661950533) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-977330976467 : Int) * 549755813888 = (-977330976467 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G005082E2LogPositive.lo = q11EdgeS001G005082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1954661950533 : Int) * 1099511627776 = (-1954661950533 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G005082E2LogPositive.hi = q11EdgeS001G005082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G005082E2AtanMagnitude : Rat := ((2018895989993007839081 : Rat) / 399745113650000000000)
def q11EdgeS001G005082E2AtanReduced : Rat := ((399745113650000000000 : Rat) / 2018895989993007839081)
def q11EdgeS001G005082E2AtanRatio : Rat := ((-419915535393007839081 : Rat) / 8475329073622031356324)
def q11EdgeS001G005082E2AtanDown : Rat := ((-27237999247 : Rat) / 549755813888)
def q11EdgeS001G005082E2AtanUp : Rat := ((-54475998493 : Rat) / 1099511627776)
def q11EdgeS001G005082E2AtanIndex : Nat := 1
theorem q11EdgeS001G005082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G005082E2AtanArgument = q11EdgeS001G005082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G005082E2AtanArgument = N3.frac (2018895989993007839081) (399745113650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt5 : (0 : Int) * 399745113650000000000 ≤ (2018895989993007839081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2018895989993007839081 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G005082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G005082E2AtanMagnitude = N3.frac (2018895989993007839081) (399745113650000000000) := rfl
  have hInt8 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2018895989993007839081 : Int) * 399745113650000000000 = (2018895989993007839081 : Int) * 399745113650000000000 := rfl
  have hBridge11 : q11EdgeS001G005082E2AtanArgument = q11EdgeS001G005082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G005082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G005082E2AtanMagnitude = q11EdgeS001G005082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G005082E2AtanMagnitude = N3.frac (2018895989993007839081) (399745113650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt5 : (1 : Int) * 399745113650000000000 < (2018895989993007839081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1619150876343007839080 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G005082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2018895989993007839081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2018895989993007839081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 399745113650000000000 * (2018895989993007839081 : Int) = (399745113650000000000 : Int) * 1 * (2018895989993007839081 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G005082E2AtanMagnitude) = N3.frac (399745113650000000000) (2018895989993007839081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G005082E2AtanReduced = N3.frac (399745113650000000000) (2018895989993007839081) := rfl
  have hInt14 : (2018895989993007839081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2018895989993007839081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (399745113650000000000 : Int) * 2018895989993007839081 = (399745113650000000000 : Int) * 2018895989993007839081 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G005082E2AtanMagnitude) = q11EdgeS001G005082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G005082E2AtanIndex_exact : atIdx q11EdgeS001G005082E2AtanReduced = q11EdgeS001G005082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G005082E2AtanReduced = N3.frac (399745113650000000000) (2018895989993007839081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2018895989993007839081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2018895989993007839080 rfl
  have hInt12 : (1 : Int) * 2018895989993007839081 ≤ (399745113650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1179064919206992160919 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G005082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2018895989993007839081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2018895989993007839080 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (399745113650000000000 : Int) * 8 < (3 : Int) * 2018895989993007839081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2858727060779023517242 rfl
  have hBridge25 : q11EdgeS001G005082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G005082E2AtanIndex]
theorem q11EdgeS001G005082E2AtanRatio_exact : (q11EdgeS001G005082E2AtanReduced - (q11EdgeS001G005082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G005082E2AtanReduced * ((q11EdgeS001G005082E2AtanIndex : Rat) / 4)) = q11EdgeS001G005082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G005082E2AtanReduced = N3.frac (399745113650000000000) (2018895989993007839081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G005082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G005082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G005082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G005082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2018895989993007839081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8075583959972031356324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((399745113650000000000 : Int) * 4 - (1 : Int) * 2018895989993007839081) * (8075583959972031356324 : Int) = (-419915535393007839081 : Int) * 2018895989993007839081 * 4 := rfl
  have hBridge16 : (q11EdgeS001G005082E2AtanReduced - ((q11EdgeS001G005082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-419915535393007839081) (8075583959972031356324) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2018895989993007839081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2018895989993007839081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399745113650000000000 : Int) * (1 : Int) * (2018895989993007839081 : Int) = (99936278412500000000 : Int) * 2018895989993007839081 * 4 := rfl
  have hBridge22 : (q11EdgeS001G005082E2AtanReduced * ((q11EdgeS001G005082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (99936278412500000000) (2018895989993007839081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2018895989993007839081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2018895989993007839081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2018895989993007839081 + (99936278412500000000 : Int) * 1) * (2018895989993007839081 : Int) = (2118832268405507839081 : Int) * 1 * 2018895989993007839081 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G005082E2AtanReduced * ((q11EdgeS001G005082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2118832268405507839081) (2018895989993007839081) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8075583959972031356324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2018895989993007839081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8475329073622031356324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2118832268405507839081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-419915535393007839081 : Int) * 2018895989993007839081 * (8475329073622031356324 : Int) = (-419915535393007839081 : Int) * 8075583959972031356324 * (2118832268405507839081 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082E2AtanReduced - ((q11EdgeS001G005082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082E2AtanReduced * ((q11EdgeS001G005082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-419915535393007839081) (8475329073622031356324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G005082E2AtanRatio = N3.frac (-419915535393007839081) (8475329073622031356324) := rfl
  have hInt35 : (8475329073622031356324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8475329073622031356324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-419915535393007839081 : Int) * 8475329073622031356324 = (-419915535393007839081 : Int) * 8475329073622031356324 := rfl
  have hBridge38 : ((q11EdgeS001G005082E2AtanReduced - ((q11EdgeS001G005082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082E2AtanReduced * ((q11EdgeS001G005082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G005082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G005082E2AtanDown_exact : rdn q11EdgeS001G005082E2AtanRatio = q11EdgeS001G005082E2AtanDown := by
  have hBridge1 : q11EdgeS001G005082E2AtanRatio = N3.frac (-419915535393007839081) (8475329073622031356324) := rfl
  have hInt2 : 0 < (8475329073622031356324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-54475998494 : Int) * 8475329073622031356324 ≤ (-419915535393007839081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2391606255648423462200 rfl
  have hInt4 : (-419915535393007839081 : Int) * 1099511627776 < ((-54475998494 : Int)+1) * 8475329073622031356324 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6083722817973607894123 rfl
  have hBridge5 : (rdn q11EdgeS001G005082E2AtanRatio) = N3.frac (-54475998494) 1099511627776 := root129_rdn_cert (-54475998494 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082E2AtanDown = N3.frac (-27237999247) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-54475998494 : Int) * 549755813888 = (-27237999247 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G005082E2AtanRatio) = q11EdgeS001G005082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G005082E2AtanUp_exact : rup q11EdgeS001G005082E2AtanRatio = q11EdgeS001G005082E2AtanUp := by
  have hBridge1 : q11EdgeS001G005082E2AtanRatio = N3.frac (-419915535393007839081) (8475329073622031356324) := rfl
  have hInt2 : 0 < (8475329073622031356324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-54475998493 : Int)-1) * 8475329073622031356324 < (-419915535393007839081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2391606255648423462199 rfl
  have hInt4 : (-419915535393007839081 : Int) * 1099511627776 ≤ (-54475998493 : Int) * 8475329073622031356324 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6083722817973607894124 rfl
  have hBridge5 : (rup q11EdgeS001G005082E2AtanRatio) = N3.frac (-54475998493) 1099511627776 := root129_rup_cert (-54475998493 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082E2AtanUp = N3.frac (-54475998493) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-54475998493 : Int) * 1099511627776 = (-54475998493 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G005082E2AtanRatio) = q11EdgeS001G005082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G005082E2AtanH0 : Rat := ((8730649653284082567591466797394352537053403469454786885519672687512610294794813557032247315003997923443582494652684924837 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G005082E2AtanH1 : Rat := ((9622803671079295599851207452582541425102710176402058545696368819890388490222428130853398378249147 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G005082E2AtanH2 : Rat := ((19098159241035330496908367068506231964289218498470982185061119685938193637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G005082E2AtanH3 : Rat := ((9025810493003325520395032340047615956849492251775 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G005082E2AtanH4 : Rat := ((3317868826513414077338903 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G005082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082E2AtanP1 : Rat := ((741908602979572567009 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G005082E2AtanP2 : Rat := ((550428375175101032453959436872601795206081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G005082E2AtanP3 : Rat := ((408367546866475248621540323396710514167288484039444475336781729 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G005082E2AtanP4 : Rat := ((302971396197901778539570681873845132285873933953714605921297962057507326073259378561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G005082E2AtanP5 : Rat := ((224777085295955892153485914052865062386676777218433449498052634168836980009602749812986567170482870494049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G005082E2AtanP6 : Rat := ((166764053333742858649415965684882230386429927305201311967765896377057457204188348309162408598884488401211654093416482988229441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G005082E2AtanH6_exact : hsum (-q11EdgeS001G005082E2AtanDown ^ 2) 6 0 = q11EdgeS001G005082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G005082E2AtanDown = N3.frac (-27237999247) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27237999247 : Int) * (-27237999247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (741908602979572567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E2AtanDown ^ 2) = (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) := pow_two q11EdgeS001G005082E2AtanDown
  have hBridge8 : (q11EdgeS001G005082E2AtanDown ^ 2) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082E2AtanDown ^ 2)) = N3.frac (-741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G005082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G005082E2AtanH5_exact : hsum (-q11EdgeS001G005082E2AtanDown ^ 2) 5 1 = q11EdgeS001G005082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G005082E2AtanDown = N3.frac (-27237999247) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27237999247 : Int) * (-27237999247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (741908602979572567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E2AtanDown ^ 2) = (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) := pow_two q11EdgeS001G005082E2AtanDown
  have hBridge8 : (q11EdgeS001G005082E2AtanDown ^ 2) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082E2AtanDown ^ 2)) = N3.frac (-741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-741908602979572567009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082E2AtanDown ^ 2)) * q11EdgeS001G005082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082E2AtanDown ^ 2)) * q11EdgeS001G005082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082E2AtanDown ^ 2)) * q11EdgeS001G005082E2AtanH6)) = q11EdgeS001G005082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082E2AtanDown ^ 2) 5 0 q11EdgeS001G005082E2AtanH6 q11EdgeS001G005082E2AtanH5 q11EdgeS001G005082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9388cf8630b4f634 : q11EdgeS001G005082E2AtanH4 = N3.frac (3317868826513414077338903) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G005082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E2AtanH4_exact : hsum (-q11EdgeS001G005082E2AtanDown ^ 2) 4 2 = q11EdgeS001G005082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G005082E2AtanDown = N3.frac (-27237999247) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27237999247 : Int) * (-27237999247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (741908602979572567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E2AtanDown ^ 2) = (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) := pow_two q11EdgeS001G005082E2AtanDown
  have hBridge8 : (q11EdgeS001G005082E2AtanDown ^ 2) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082E2AtanDown ^ 2)) = N3.frac (-741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082E2AtanH4 = N3.frac (3317868826513414077338903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9388cf8630b4f634
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-741908602979572567009 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-741908602979572567009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082E2AtanDown ^ 2)) * q11EdgeS001G005082E2AtanH5) = N3.frac (-741908602979572567009) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-741908602979572567009 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3317868826513414077338903 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082E2AtanDown ^ 2)) * q11EdgeS001G005082E2AtanH5)) = N3.frac (3317868826513414077338903) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3317868826513414077338903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3317868826513414077338903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082E2AtanDown ^ 2)) * q11EdgeS001G005082E2AtanH5)) = q11EdgeS001G005082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082E2AtanDown ^ 2) 4 1 q11EdgeS001G005082E2AtanH5 q11EdgeS001G005082E2AtanH4 q11EdgeS001G005082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_66c604024894aecd : q11EdgeS001G005082E2AtanH3 = N3.frac (9025810493003325520395032340047615956849492251775) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G005082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E2AtanH3_exact : hsum (-q11EdgeS001G005082E2AtanDown ^ 2) 3 3 = q11EdgeS001G005082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G005082E2AtanDown = N3.frac (-27237999247) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27237999247 : Int) * (-27237999247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (741908602979572567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E2AtanDown ^ 2) = (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) := pow_two q11EdgeS001G005082E2AtanDown
  have hBridge8 : (q11EdgeS001G005082E2AtanDown ^ 2) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082E2AtanDown ^ 2)) = N3.frac (-741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082E2AtanH3 = N3.frac (9025810493003325520395032340047615956849492251775) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_66c604024894aecd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082E2AtanH4 = N3.frac (3317868826513414077338903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9388cf8630b4f634
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-741908602979572567009 : Int) * (3317868826513414077338903 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2461555425948040855752508912055032467370051127 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082E2AtanDown ^ 2)) * q11EdgeS001G005082E2AtanH4) = N3.frac (-2461555425948040855752508912055032467370051127) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2461555425948040855752508912055032467370051127 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9025810493003325520395032340047615956849492251775 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082E2AtanDown ^ 2)) * q11EdgeS001G005082E2AtanH4)) = N3.frac (9025810493003325520395032340047615956849492251775) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9025810493003325520395032340047615956849492251775 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9025810493003325520395032340047615956849492251775 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082E2AtanDown ^ 2)) * q11EdgeS001G005082E2AtanH4)) = q11EdgeS001G005082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082E2AtanDown ^ 2) 3 2 q11EdgeS001G005082E2AtanH4 q11EdgeS001G005082E2AtanH3 q11EdgeS001G005082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e9bd35ac296adf22 : q11EdgeS001G005082E2AtanH2 = N3.frac (19098159241035330496908367068506231964289218498470982185061119685938193637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G005082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E2AtanH2_exact : hsum (-q11EdgeS001G005082E2AtanDown ^ 2) 2 4 = q11EdgeS001G005082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G005082E2AtanDown = N3.frac (-27237999247) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27237999247 : Int) * (-27237999247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (741908602979572567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E2AtanDown ^ 2) = (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) := pow_two q11EdgeS001G005082E2AtanDown
  have hBridge8 : (q11EdgeS001G005082E2AtanDown ^ 2) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082E2AtanDown ^ 2)) = N3.frac (-741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082E2AtanH2 = N3.frac (19098159241035330496908367068506231964289218498470982185061119685938193637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e9bd35ac296adf22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082E2AtanH3 = N3.frac (9025810493003325520395032340047615956849492251775) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_66c604024894aecd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-741908602979572567009 : Int) * (9025810493003325520395032340047615956849492251775 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-6696326453622464372155236345136517981051114477065869169879492486690975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082E2AtanDown ^ 2)) * q11EdgeS001G005082E2AtanH3) = N3.frac (-6696326453622464372155236345136517981051114477065869169879492486690975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-6696326453622464372155236345136517981051114477065869169879492486690975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19098159241035330496908367068506231964289218498470982185061119685938193637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082E2AtanDown ^ 2)) * q11EdgeS001G005082E2AtanH3)) = N3.frac (19098159241035330496908367068506231964289218498470982185061119685938193637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19098159241035330496908367068506231964289218498470982185061119685938193637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19098159241035330496908367068506231964289218498470982185061119685938193637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082E2AtanDown ^ 2)) * q11EdgeS001G005082E2AtanH3)) = q11EdgeS001G005082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082E2AtanDown ^ 2) 2 3 q11EdgeS001G005082E2AtanH3 q11EdgeS001G005082E2AtanH2 q11EdgeS001G005082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a3098ddb7bddcc76 : q11EdgeS001G005082E2AtanH1 = N3.frac (9622803671079295599851207452582541425102710176402058545696368819890388490222428130853398378249147) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G005082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E2AtanH1_exact : hsum (-q11EdgeS001G005082E2AtanDown ^ 2) 1 5 = q11EdgeS001G005082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G005082E2AtanDown = N3.frac (-27237999247) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27237999247 : Int) * (-27237999247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (741908602979572567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E2AtanDown ^ 2) = (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) := pow_two q11EdgeS001G005082E2AtanDown
  have hBridge8 : (q11EdgeS001G005082E2AtanDown ^ 2) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082E2AtanDown ^ 2)) = N3.frac (-741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082E2AtanH1 = N3.frac (9622803671079295599851207452582541425102710176402058545696368819890388490222428130853398378249147) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a3098ddb7bddcc76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082E2AtanH2 = N3.frac (19098159241035330496908367068506231964289218498470982185061119685938193637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e9bd35ac296adf22
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-741908602979572567009 : Int) * (19098159241035330496908367068506231964289218498470982185061119685938193637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-14169088641997935954456885799617529452460617824245943713135309151266913201946225695512599921733 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082E2AtanDown ^ 2)) * q11EdgeS001G005082E2AtanH2) = N3.frac (-14169088641997935954456885799617529452460617824245943713135309151266913201946225695512599921733) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-14169088641997935954456885799617529452460617824245943713135309151266913201946225695512599921733 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9622803671079295599851207452582541425102710176402058545696368819890388490222428130853398378249147 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082E2AtanDown ^ 2)) * q11EdgeS001G005082E2AtanH2)) = N3.frac (9622803671079295599851207452582541425102710176402058545696368819890388490222428130853398378249147) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9622803671079295599851207452582541425102710176402058545696368819890388490222428130853398378249147 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9622803671079295599851207452582541425102710176402058545696368819890388490222428130853398378249147 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082E2AtanDown ^ 2)) * q11EdgeS001G005082E2AtanH2)) = q11EdgeS001G005082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082E2AtanDown ^ 2) 1 4 q11EdgeS001G005082E2AtanH2 q11EdgeS001G005082E2AtanH1 q11EdgeS001G005082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0511dbba613112a6 : q11EdgeS001G005082E2AtanH0 = N3.frac (8730649653284082567591466797394352537053403469454786885519672687512610294794813557032247315003997923443582494652684924837) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G005082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E2AtanH0_exact : hsum (-q11EdgeS001G005082E2AtanDown ^ 2) 0 6 = q11EdgeS001G005082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G005082E2AtanDown = N3.frac (-27237999247) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27237999247 : Int) * (-27237999247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (741908602979572567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E2AtanDown ^ 2) = (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) := pow_two q11EdgeS001G005082E2AtanDown
  have hBridge8 : (q11EdgeS001G005082E2AtanDown ^ 2) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082E2AtanDown ^ 2)) = N3.frac (-741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082E2AtanH0 = N3.frac (8730649653284082567591466797394352537053403469454786885519672687512610294794813557032247315003997923443582494652684924837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0511dbba613112a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082E2AtanH1 = N3.frac (9622803671079295599851207452582541425102710176402058545696368819890388490222428130853398378249147) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a3098ddb7bddcc76
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-741908602979572567009 : Int) * (9622803671079295599851207452582541425102710176402058545696368819890388490222428130853398378249147 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-7139240828357142523533135213495260361079511163630567564540857812920965252407868154980369679280969061695328477754591323 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082E2AtanDown ^ 2)) * q11EdgeS001G005082E2AtanH1) = N3.frac (-7139240828357142523533135213495260361079511163630567564540857812920965252407868154980369679280969061695328477754591323) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-7139240828357142523533135213495260361079511163630567564540857812920965252407868154980369679280969061695328477754591323 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8730649653284082567591466797394352537053403469454786885519672687512610294794813557032247315003997923443582494652684924837 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082E2AtanDown ^ 2)) * q11EdgeS001G005082E2AtanH1)) = N3.frac (8730649653284082567591466797394352537053403469454786885519672687512610294794813557032247315003997923443582494652684924837) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8730649653284082567591466797394352537053403469454786885519672687512610294794813557032247315003997923443582494652684924837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8730649653284082567591466797394352537053403469454786885519672687512610294794813557032247315003997923443582494652684924837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082E2AtanDown ^ 2)) * q11EdgeS001G005082E2AtanH1)) = q11EdgeS001G005082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082E2AtanDown ^ 2) 0 5 q11EdgeS001G005082E2AtanH1 q11EdgeS001G005082E2AtanH0 q11EdgeS001G005082E2AtanH1_exact hBridge33
theorem q11EdgeS001G005082E2AtanP0_exact : (q11EdgeS001G005082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G005082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G005082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_226f48ef609fe382 : q11EdgeS001G005082E2AtanP1 = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G005082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E2AtanP1_exact : (q11EdgeS001G005082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G005082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G005082E2AtanP1 = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_226f48ef609fe382
  have hBridge2 : q11EdgeS001G005082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082E2AtanDown = N3.frac (-27237999247) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27237999247 : Int) * (-27237999247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (741908602979572567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082E2AtanDown ^ 2) = (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) := pow_two q11EdgeS001G005082E2AtanDown
  have hBridge10 : (q11EdgeS001G005082E2AtanDown ^ 2) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (741908602979572567009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (741908602979572567009 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082E2AtanP0 * (q11EdgeS001G005082E2AtanDown ^ 2)) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (741908602979572567009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (741908602979572567009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082E2AtanP0 * (q11EdgeS001G005082E2AtanDown ^ 2)) = q11EdgeS001G005082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082E2AtanDown ^ 2) 0 q11EdgeS001G005082E2AtanP0 q11EdgeS001G005082E2AtanP1 q11EdgeS001G005082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7ab82e4cebeea17e : q11EdgeS001G005082E2AtanP2 = N3.frac (550428375175101032453959436872601795206081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G005082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E2AtanP2_exact : (q11EdgeS001G005082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G005082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G005082E2AtanP2 = N3.frac (550428375175101032453959436872601795206081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7ab82e4cebeea17e
  have hBridge2 : q11EdgeS001G005082E2AtanP1 = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_226f48ef609fe382
  have hBridge3 : q11EdgeS001G005082E2AtanDown = N3.frac (-27237999247) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27237999247 : Int) * (-27237999247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (741908602979572567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082E2AtanDown ^ 2) = (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) := pow_two q11EdgeS001G005082E2AtanDown
  have hBridge10 : (q11EdgeS001G005082E2AtanDown ^ 2) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (741908602979572567009 : Int) * (741908602979572567009 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (550428375175101032453959436872601795206081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082E2AtanP1 * (q11EdgeS001G005082E2AtanDown ^ 2)) = N3.frac (550428375175101032453959436872601795206081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (550428375175101032453959436872601795206081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (550428375175101032453959436872601795206081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082E2AtanP1 * (q11EdgeS001G005082E2AtanDown ^ 2)) = q11EdgeS001G005082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082E2AtanDown ^ 2) 1 q11EdgeS001G005082E2AtanP1 q11EdgeS001G005082E2AtanP2 q11EdgeS001G005082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0f1272209c25c4ca : q11EdgeS001G005082E2AtanP3 = N3.frac (408367546866475248621540323396710514167288484039444475336781729) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G005082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E2AtanP3_exact : (q11EdgeS001G005082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G005082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G005082E2AtanP3 = N3.frac (408367546866475248621540323396710514167288484039444475336781729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0f1272209c25c4ca
  have hBridge2 : q11EdgeS001G005082E2AtanP2 = N3.frac (550428375175101032453959436872601795206081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7ab82e4cebeea17e
  have hBridge3 : q11EdgeS001G005082E2AtanDown = N3.frac (-27237999247) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27237999247 : Int) * (-27237999247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (741908602979572567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082E2AtanDown ^ 2) = (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) := pow_two q11EdgeS001G005082E2AtanDown
  have hBridge10 : (q11EdgeS001G005082E2AtanDown ^ 2) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (550428375175101032453959436872601795206081 : Int) * (741908602979572567009 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (408367546866475248621540323396710514167288484039444475336781729 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082E2AtanP2 * (q11EdgeS001G005082E2AtanDown ^ 2)) = N3.frac (408367546866475248621540323396710514167288484039444475336781729) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (408367546866475248621540323396710514167288484039444475336781729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (408367546866475248621540323396710514167288484039444475336781729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082E2AtanP2 * (q11EdgeS001G005082E2AtanDown ^ 2)) = q11EdgeS001G005082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082E2AtanDown ^ 2) 2 q11EdgeS001G005082E2AtanP2 q11EdgeS001G005082E2AtanP3 q11EdgeS001G005082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f02676edc5247b0d : q11EdgeS001G005082E2AtanP4 = N3.frac (302971396197901778539570681873845132285873933953714605921297962057507326073259378561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G005082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E2AtanP4_exact : (q11EdgeS001G005082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G005082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G005082E2AtanP4 = N3.frac (302971396197901778539570681873845132285873933953714605921297962057507326073259378561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f02676edc5247b0d
  have hBridge2 : q11EdgeS001G005082E2AtanP3 = N3.frac (408367546866475248621540323396710514167288484039444475336781729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0f1272209c25c4ca
  have hBridge3 : q11EdgeS001G005082E2AtanDown = N3.frac (-27237999247) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27237999247 : Int) * (-27237999247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (741908602979572567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082E2AtanDown ^ 2) = (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) := pow_two q11EdgeS001G005082E2AtanDown
  have hBridge10 : (q11EdgeS001G005082E2AtanDown ^ 2) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (408367546866475248621540323396710514167288484039444475336781729 : Int) * (741908602979572567009 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (302971396197901778539570681873845132285873933953714605921297962057507326073259378561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082E2AtanP3 * (q11EdgeS001G005082E2AtanDown ^ 2)) = N3.frac (302971396197901778539570681873845132285873933953714605921297962057507326073259378561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (302971396197901778539570681873845132285873933953714605921297962057507326073259378561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (302971396197901778539570681873845132285873933953714605921297962057507326073259378561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082E2AtanP3 * (q11EdgeS001G005082E2AtanDown ^ 2)) = q11EdgeS001G005082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082E2AtanDown ^ 2) 3 q11EdgeS001G005082E2AtanP3 q11EdgeS001G005082E2AtanP4 q11EdgeS001G005082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c632b8f7f4cb04b1 : q11EdgeS001G005082E2AtanP5 = N3.frac (224777085295955892153485914052865062386676777218433449498052634168836980009602749812986567170482870494049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G005082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E2AtanP5_exact : (q11EdgeS001G005082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G005082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G005082E2AtanP5 = N3.frac (224777085295955892153485914052865062386676777218433449498052634168836980009602749812986567170482870494049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c632b8f7f4cb04b1
  have hBridge2 : q11EdgeS001G005082E2AtanP4 = N3.frac (302971396197901778539570681873845132285873933953714605921297962057507326073259378561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f02676edc5247b0d
  have hBridge3 : q11EdgeS001G005082E2AtanDown = N3.frac (-27237999247) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27237999247 : Int) * (-27237999247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (741908602979572567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082E2AtanDown ^ 2) = (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) := pow_two q11EdgeS001G005082E2AtanDown
  have hBridge10 : (q11EdgeS001G005082E2AtanDown ^ 2) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (302971396197901778539570681873845132285873933953714605921297962057507326073259378561 : Int) * (741908602979572567009 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (224777085295955892153485914052865062386676777218433449498052634168836980009602749812986567170482870494049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082E2AtanP4 * (q11EdgeS001G005082E2AtanDown ^ 2)) = N3.frac (224777085295955892153485914052865062386676777218433449498052634168836980009602749812986567170482870494049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (224777085295955892153485914052865062386676777218433449498052634168836980009602749812986567170482870494049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (224777085295955892153485914052865062386676777218433449498052634168836980009602749812986567170482870494049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082E2AtanP4 * (q11EdgeS001G005082E2AtanDown ^ 2)) = q11EdgeS001G005082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082E2AtanDown ^ 2) 4 q11EdgeS001G005082E2AtanP4 q11EdgeS001G005082E2AtanP5 q11EdgeS001G005082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f694e107c295b66b : q11EdgeS001G005082E2AtanP6 = N3.frac (166764053333742858649415965684882230386429927305201311967765896377057457204188348309162408598884488401211654093416482988229441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G005082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E2AtanP6_exact : (q11EdgeS001G005082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G005082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G005082E2AtanP6 = N3.frac (166764053333742858649415965684882230386429927305201311967765896377057457204188348309162408598884488401211654093416482988229441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f694e107c295b66b
  have hBridge2 : q11EdgeS001G005082E2AtanP5 = N3.frac (224777085295955892153485914052865062386676777218433449498052634168836980009602749812986567170482870494049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c632b8f7f4cb04b1
  have hBridge3 : q11EdgeS001G005082E2AtanDown = N3.frac (-27237999247) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27237999247 : Int) * (-27237999247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (741908602979572567009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082E2AtanDown ^ 2) = (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanDown) := pow_two q11EdgeS001G005082E2AtanDown
  have hBridge10 : (q11EdgeS001G005082E2AtanDown ^ 2) = N3.frac (741908602979572567009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (224777085295955892153485914052865062386676777218433449498052634168836980009602749812986567170482870494049 : Int) * (741908602979572567009 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (166764053333742858649415965684882230386429927305201311967765896377057457204188348309162408598884488401211654093416482988229441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082E2AtanP5 * (q11EdgeS001G005082E2AtanDown ^ 2)) = N3.frac (166764053333742858649415965684882230386429927305201311967765896377057457204188348309162408598884488401211654093416482988229441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166764053333742858649415965684882230386429927305201311967765896377057457204188348309162408598884488401211654093416482988229441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (166764053333742858649415965684882230386429927305201311967765896377057457204188348309162408598884488401211654093416482988229441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082E2AtanP5 * (q11EdgeS001G005082E2AtanDown ^ 2)) = q11EdgeS001G005082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082E2AtanDown ^ 2) 5 q11EdgeS001G005082E2AtanP5 q11EdgeS001G005082E2AtanP6 q11EdgeS001G005082E2AtanP5_exact hBridge19
def q11EdgeS001G005082E2AtanSeries : QI := ⟨((-934339649029026623932923571995787644778292268522629393006405316721102903461006507115721168982183889573919907758648566587495146047339233323747318868477704263 : Rat) / (45045 * 2 ^ 507)), ((-934339649011861167228945760390878758137089137208168270736522776575747760953698344392677049934717370786064162995008787020567568765483895199274599512491198393 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G005082E2AtanShifted : QI := ⟨((351837719190499624661880958116450562624427416460915807022652856633990439150008210006941270117855794661307897006736949079838851390671112492587338864395029774601381990408297 : Rat) / (4295825958251953125 * 2 ^ 507)), ((351837719192136650184277520775492482765466084956782822713041707058961224766742764946218160666884472745775143205266935449276657529435110489348367949000295792296076412411799 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS001G005082E2AtanPositive : QI := ⟨((2475478318217591978962813376180732914808927569087641805935369221489942236437444448506980807558199432465000836530799116114472025998364217563276604216357973756469172578328681 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2475478318219229004494209565300509802633971616605334944905274590528439014085567849862022489785636836460400510787728782217727074000319496285050462361089546386107664822919063 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS001G005082E2AtanValue : QI := ⟨((756091713101 : Rat) / 549755813888), ((378045856551 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_65e333c3f0613482 : q11EdgeS001G005082E2AtanSeries.lo = N3.frac (-934339649029026623932923571995787644778292268522629393006405316721102903461006507115721168982183889573919907758648566587495146047339233323747318868477704263) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_07fa284059dc9d5e : q11EdgeS001G005082E2AtanSeries.hi = N3.frac (-934339649011861167228945760390878758137089137208168270736522776575747760953698344392677049934717370786064162995008787020567568765483895199274599512491198393) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E2AtanSeries_exact : atser q11EdgeS001G005082E2AtanRatio = q11EdgeS001G005082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G005082E2AtanRatio q11EdgeS001G005082E2AtanDown q11EdgeS001G005082E2AtanUp q11EdgeS001G005082E2AtanH0 q11EdgeS001G005082E2AtanP6 q11EdgeS001G005082E2AtanSeries
    q11EdgeS001G005082E2AtanDown_exact q11EdgeS001G005082E2AtanUp_exact q11EdgeS001G005082E2AtanH0_exact q11EdgeS001G005082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082E2AtanDown = N3.frac (-27237999247) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G005082E2AtanUp = N3.frac (-54475998493) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G005082E2AtanH0 = N3.frac (8730649653284082567591466797394352537053403469454786885519672687512610294794813557032247315003997923443582494652684924837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0511dbba613112a6
  have hBridge7 : q11EdgeS001G005082E2AtanP6 = N3.frac (166764053333742858649415965684882230386429927305201311967765896377057457204188348309162408598884488401211654093416482988229441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f694e107c295b66b
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-27237999247 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27237999246 rfl
  have hBridge11 : q11EdgeS001G005082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-27237999247 : Int) * (8730649653284082567591466797394352537053403469454786885519672687512610294794813557032247315003997923443582494652684924837 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-237805428681972652053142199231052875966313143299796672688330319866154945512625579685949743920796667240745863636332213509238457597739 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanH0) = N3.frac (-237805428681972652053142199231052875966313143299796672688330319866154945512625579685949743920796667240745863636332213509238457597739) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS001G005082E2AtanDown) = N3.frac (27237999247) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-27237999247) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (27237999247 : Int) * (166764053333742858649415965684882230386429927305201311967765896377057457204188348309162408598884488401211654093416482988229441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4542319159131155823584419510314600030549258878957338074561419573790571047403416956491139408617122020112183268084102631290781823821230927 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS001G005082E2AtanDown) * q11EdgeS001G005082E2AtanP6) = N3.frac (4542319159131155823584419510314600030549258878957338074561419573790571047403416956491139408617122020112183268084102631290781823821230927) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4542319159131155823584419510314600030549258878957338074561419573790571047403416956491139408617122020112183268084102631290781823821230927 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (4542319159131155823584419510314600030549258878957338074561419573790571047403416956491139408617122020112183268084102631290781823821230927 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS001G005082E2AtanDown) * q11EdgeS001G005082E2AtanP6) / (13 : Rat)) = N3.frac (4542319159131155823584419510314600030549258878957338074561419573790571047403416956491139408617122020112183268084102631290781823821230927) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-237805428681972652053142199231052875966313143299796672688330319866154945512625579685949743920796667240745863636332213509238457597739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (4542319159131155823584419510314600030549258878957338074561419573790571047403416956491139408617122020112183268084102631290781823821230927 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-934339649029026623932923571995787644778292268522629393006405316721102903461006507115721168982183889573919907758648566587495146047339233323747318868477704263 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanH0) - (((-q11EdgeS001G005082E2AtanDown) * q11EdgeS001G005082E2AtanP6) / (13 : Rat))) = N3.frac (-934339649029026623932923571995787644778292268522629393006405316721102903461006507115721168982183889573919907758648566587495146047339233323747318868477704263) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-237805428681972652053142199231052875966313143299796672688330319866154945512625579685949743920796667240745863636332213509238457597739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (4542319159131155823584419510314600030549258878957338074561419573790571047403416956491139408617122020112183268084102631290781823821230927 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-934339649029026592454651799216877787338265062042451181300041285546750046750368860747063810476504381090323806041992967210065098224507998478629279787347380153 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanH0) + (((-q11EdgeS001G005082E2AtanDown) * q11EdgeS001G005082E2AtanP6) / (13 : Rat))) = N3.frac (-934339649029026592454651799216877787338265062042451181300041285546750046750368860747063810476504381090323806041992967210065098224507998478629279787347380153) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-54475998493 : Int) * 549755813888 - (-27237999247 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS001G005082E2AtanUp - q11EdgeS001G005082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-934339649029026592454651799216877787338265062042451181300041285546750046750368860747063810476504381090323806041992967210065098224507998478629279787347380153 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-934339649011861167228945760390878758137089137208168270736522776575747760953698344392677049934717370786064162995008787020567568765483895199274599512491198393 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanH0) + (((-q11EdgeS001G005082E2AtanDown) * q11EdgeS001G005082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G005082E2AtanUp - q11EdgeS001G005082E2AtanDown)) = N3.frac (-934339649011861167228945760390878758137089137208168270736522776575747760953698344392677049934717370786064162995008787020567568765483895199274599512491198393) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS001G005082E2AtanSeries.lo = N3.frac (-934339649029026623932923571995787644778292268522629393006405316721102903461006507115721168982183889573919907758648566587495146047339233323747318868477704263) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65e333c3f0613482
  have hBridge53 : q11EdgeS001G005082E2AtanSeries.hi = N3.frac (-934339649011861167228945760390878758137089137208168270736522776575747760953698344392677049934717370786064162995008787020567568765483895199274599512491198393) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_07fa284059dc9d5e
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-934339649029026623932923571995787644778292268522629393006405316721102903461006507115721168982183889573919907758648566587495146047339233323747318868477704263 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-934339649029026623932923571995787644778292268522629393006405316721102903461006507115721168982183889573919907758648566587495146047339233323747318868477704263 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanH0) - (((-q11EdgeS001G005082E2AtanDown) * q11EdgeS001G005082E2AtanP6) / (13 : Rat))) = q11EdgeS001G005082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-934339649011861167228945760390878758137089137208168270736522776575747760953698344392677049934717370786064162995008787020567568765483895199274599512491198393 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-934339649011861167228945760390878758137089137208168270736522776575747760953698344392677049934717370786064162995008787020567568765483895199274599512491198393 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS001G005082E2AtanDown * q11EdgeS001G005082E2AtanH0) + (((-q11EdgeS001G005082E2AtanDown) * q11EdgeS001G005082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G005082E2AtanUp - q11EdgeS001G005082E2AtanDown)) = q11EdgeS001G005082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a775b49090904400 : q11EdgeS001G005082E2AtanShifted.lo = N3.frac (351837719190499624661880958116450562624427416460915807022652856633990439150008210006941270117855794661307897006736949079838851390671112492587338864395029774601381990408297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c83a4ef2521bc6f : q11EdgeS001G005082E2AtanShifted.hi = N3.frac (351837719192136650184277520775492482765466084956782822713041707058961224766742764946218160666884472745775143205266935449276657529435110489348367949000295792296076412411799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E2AtanShifted_exact : atanS q11EdgeS001G005082E2AtanReduced = q11EdgeS001G005082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G005082E2AtanReduced q11EdgeS001G005082E2AtanRatio q11EdgeS001G005082E2AtanIndex q11EdgeS001G005082E2AtanSeries q11EdgeS001G005082E2AtanShifted
    q11EdgeS001G005082E2AtanIndex_exact q11EdgeS001G005082E2AtanRatio_exact q11EdgeS001G005082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G005082E2AtanSeries.lo = N3.frac (-934339649029026623932923571995787644778292268522629393006405316721102903461006507115721168982183889573919907758648566587495146047339233323747318868477704263) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65e333c3f0613482
  have hBridge9 : q11EdgeS001G005082E2AtanSeries.hi = N3.frac (-934339649011861167228945760390878758137089137208168270736522776575747760953698344392677049934717370786064162995008787020567568765483895199274599512491198393) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_07fa284059dc9d5e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-934339649029026623932923571995787644778292268522629393006405316721102903461006507115721168982183889573919907758648566587495146047339233323747318868477704263 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (351837719190499624661880958116450562624427416460915807022652856633990439150008210006941270117855794661307897006736949079838851390671112492587338864395029774601381990408297 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G005082E2AtanSeries.lo) = N3.frac (351837719190499624661880958116450562624427416460915807022652856633990439150008210006941270117855794661307897006736949079838851390671112492587338864395029774601381990408297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-934339649011861167228945760390878758137089137208168270736522776575747760953698344392677049934717370786064162995008787020567568765483895199274599512491198393 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (351837719192136650184277520775492482765466084956782822713041707058961224766742764946218160666884472745775143205266935449276657529435110489348367949000295792296076412411799 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G005082E2AtanSeries.hi) = N3.frac (351837719192136650184277520775492482765466084956782822713041707058961224766742764946218160666884472745775143205266935449276657529435110489348367949000295792296076412411799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G005082E2AtanShifted.lo = N3.frac (351837719190499624661880958116450562624427416460915807022652856633990439150008210006941270117855794661307897006736949079838851390671112492587338864395029774601381990408297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a775b49090904400
  have hBridge21 : q11EdgeS001G005082E2AtanShifted.hi = N3.frac (351837719192136650184277520775492482765466084956782822713041707058961224766742764946218160666884472745775143205266935449276657529435110489348367949000295792296076412411799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c83a4ef2521bc6f
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (351837719190499624661880958116450562624427416460915807022652856633990439150008210006941270117855794661307897006736949079838851390671112492587338864395029774601381990408297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (351837719190499624661880958116450562624427416460915807022652856633990439150008210006941270117855794661307897006736949079838851390671112492587338864395029774601381990408297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G005082E2AtanSeries.lo) = q11EdgeS001G005082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (351837719192136650184277520775492482765466084956782822713041707058961224766742764946218160666884472745775143205266935449276657529435110489348367949000295792296076412411799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (351837719192136650184277520775492482765466084956782822713041707058961224766742764946218160666884472745775143205266935449276657529435110489348367949000295792296076412411799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G005082E2AtanSeries.hi) = q11EdgeS001G005082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G005082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0013b951f141ce37 : q11EdgeS001G005082E2AtanPositive.lo = N3.frac (2475478318217591978962813376180732914808927569087641805935369221489942236437444448506980807558199432465000836530799116114472025998364217563276604216357973756469172578328681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7497339cfe304092 : q11EdgeS001G005082E2AtanPositive.hi = N3.frac (2475478318219229004494209565300509802633971616605334944905274590528439014085567849862022489785636836460400510787728782217727074000319496285050462361089546386107664822919063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E2AtanPositive_exact : atanP q11EdgeS001G005082E2AtanMagnitude = q11EdgeS001G005082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G005082E2AtanMagnitude q11EdgeS001G005082E2AtanReduced q11EdgeS001G005082E2AtanShifted q11EdgeS001G005082E2AtanPositive
    q11EdgeS001G005082E2AtanReduced_exact q11EdgeS001G005082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082E2AtanMagnitude = N3.frac (2018895989993007839081) (399745113650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt7 : (1 : Int) * 399745113650000000000 < (2018895989993007839081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1619150876343007839080 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G005082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G005082E2AtanShifted.lo = N3.frac (351837719190499624661880958116450562624427416460915807022652856633990439150008210006941270117855794661307897006736949079838851390671112492587338864395029774601381990408297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a775b49090904400
  have hBridge24 : q11EdgeS001G005082E2AtanShifted.hi = N3.frac (351837719192136650184277520775492482765466084956782822713041707058961224766742764946218160666884472745775143205266935449276657529435110489348367949000295792296076412411799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c83a4ef2521bc6f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (351837719192136650184277520775492482765466084956782822713041707058961224766742764946218160666884472745775143205266935449276657529435110489348367949000295792296076412411799 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2475478318217591978962813376180732914808927569087641805935369221489942236437444448506980807558199432465000836530799116114472025998364217563276604216357973756469172578328681 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082E2AtanShifted.hi) = N3.frac (2475478318217591978962813376180732914808927569087641805935369221489942236437444448506980807558199432465000836530799116114472025998364217563276604216357973756469172578328681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (351837719190499624661880958116450562624427416460915807022652856633990439150008210006941270117855794661307897006736949079838851390671112492587338864395029774601381990408297 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2475478318219229004494209565300509802633971616605334944905274590528439014085567849862022489785636836460400510787728782217727074000319496285050462361089546386107664822919063 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082E2AtanShifted.lo) = N3.frac (2475478318219229004494209565300509802633971616605334944905274590528439014085567849862022489785636836460400510787728782217727074000319496285050462361089546386107664822919063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G005082E2AtanPositive.lo = N3.frac (2475478318217591978962813376180732914808927569087641805935369221489942236437444448506980807558199432465000836530799116114472025998364217563276604216357973756469172578328681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0013b951f141ce37
  have hBridge46 : q11EdgeS001G005082E2AtanPositive.hi = N3.frac (2475478318219229004494209565300509802633971616605334944905274590528439014085567849862022489785636836460400510787728782217727074000319496285050462361089546386107664822919063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7497339cfe304092
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2475478318217591978962813376180732914808927569087641805935369221489942236437444448506980807558199432465000836530799116114472025998364217563276604216357973756469172578328681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2475478318217591978962813376180732914808927569087641805935369221489942236437444448506980807558199432465000836530799116114472025998364217563276604216357973756469172578328681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082E2AtanShifted.hi) = q11EdgeS001G005082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2475478318219229004494209565300509802633971616605334944905274590528439014085567849862022489785636836460400510787728782217727074000319496285050462361089546386107664822919063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2475478318219229004494209565300509802633971616605334944905274590528439014085567849862022489785636836460400510787728782217727074000319496285050462361089546386107664822919063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082E2AtanShifted.lo) = q11EdgeS001G005082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G005082E2AtanValue_exact : atanI q11EdgeS001G005082E2AtanArgument = q11EdgeS001G005082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G005082E2AtanArgument q11EdgeS001G005082E2AtanMagnitude q11EdgeS001G005082E2AtanPositive q11EdgeS001G005082E2AtanValue
    q11EdgeS001G005082E2AtanMagnitude_exact q11EdgeS001G005082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082E2AtanArgument = N3.frac (2018895989993007839081) (399745113650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt7 : (0 : Int) * 399745113650000000000 ≤ (2018895989993007839081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2018895989993007839081 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G005082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082E2AtanPositive.lo = N3.frac (2475478318217591978962813376180732914808927569087641805935369221489942236437444448506980807558199432465000836530799116114472025998364217563276604216357973756469172578328681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0013b951f141ce37
  have hBridge10 : q11EdgeS001G005082E2AtanPositive.hi = N3.frac (2475478318219229004494209565300509802633971616605334944905274590528439014085567849862022489785636836460400510787728782217727074000319496285050462361089546386107664822919063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7497339cfe304092
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1512183426202 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2475478318217591978962813376180732914808927569087641805935369221489942236437444448506980807558199432465000836530799116114472025998364217563276604216357973756469172578328681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1142980655003498652455385224960758893067475247918970668062255114171345710018570645965612848580416966721213628624679946928073302083138097382352368606557351962030907857043456 rfl
  have hInt13 : (2475478318217591978962813376180732914808927569087641805935369221489942236437444448506980807558199432465000836530799116114472025998364217563276604216357973756469172578328681 : Int) * 1099511627776 < ((1512183426202 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 656944637143494884345690579404465762835828474786227738215514168981612625663174536220872763099518980042234744013576198074492509942123225006407195910818648037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS001G005082E2AtanPositive.lo) = N3.frac (1512183426202) 1099511627776 := root129_rdn_cert (1512183426202 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1512183426204 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2475478318219229004494209565300509802633971616605334944905274590528439014085567849862022489785636836460400510787728782217727074000319496285050462361089546386107664822919063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1142983969592800408703335987053071222242446914481404449984069831037281349936469593998156753030102877894665681120552522644372428191228157871119624683368742237953751030693887 rfl
  have hInt17 : (2475478318219229004494209565300509802633971616605334944905274590528439014085567849862022489785636836460400510787728782217727074000319496285050462361089546386107664822919063 : Int) * 1099511627776 ≤ (1512183426204 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 656941322554193128097739817312153433660856808223793956293699452115676985745275588188328858649833068868782691517703622358193383834033164517639939834007257762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS001G005082E2AtanPositive.hi) = N3.frac (1512183426204) 1099511627776 := root129_rup_cert (1512183426204 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G005082E2AtanValue.lo = N3.frac (756091713101) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G005082E2AtanValue.hi = N3.frac (378045856551) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1512183426202 : Int) * 549755813888 = (756091713101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G005082E2AtanPositive.lo) = q11EdgeS001G005082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1512183426204 : Int) * 274877906944 = (378045856551 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G005082E2AtanPositive.hi) = q11EdgeS001G005082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G005082E2 : EV := ⟨⟨((-716814554333 : Rat) / 1099511627776), ((-89601819231 : Rat) / 137438953472)⟩, ⟨((-977330976467 : Rat) / 1099511627776), ((-1954661950533 : Rat) / 2199023255552)⟩, ⟨((756091713101 : Rat) / 549755813888), ((378045856551 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G005082E2AtU_exact : edge q11EdgeS001G005082E2U q11EdgeS001G005082Y = q11EdgeS001G005082E2 := by
  refine q11Edge082_exact q11EdgeS001G005082E2U q11EdgeS001G005082Y q11EdgeS001G005082E2LogArgument q11EdgeS001G005082E2AtanArgument q11EdgeS001G005082E2LogValue q11EdgeS001G005082E2AtanValue q11EdgeS001G005082E2
    q11EdgeS001G005082E2LogArgument_exact q11EdgeS001G005082E2AtanArgument_exact q11EdgeS001G005082E2LogValue_exact q11EdgeS001G005082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082E2U = N3.frac (2018895989993007839081) (5006094321461720845000) := rfl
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
  have hInt18 : (0 : Int) * 5006094321461720845000 ≤ (2018895989993007839081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2018895989993007839081 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G005082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001218864292344169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001218864292344168 rfl
  have hInt22 : (0 : Int) * 1001218864292344169 ≤ (79949022730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79949022730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G005082E2LogValue.lo = N3.frac (-977330976467) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G005082E2LogValue.hi = N3.frac (-1954661950533) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-977330976467 : Int) * (1099511627776 : Int) = (-977330976467 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E2LogValue.lo) = N3.frac (-977330976467) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1954661950533 : Int) * (2199023255552 : Int) = (-1954661950533 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E2LogValue.hi) = N3.frac (-1954661950533) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G005082E2AtanValue.lo = N3.frac (756091713101) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G005082E2AtanValue.hi = N3.frac (378045856551) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-977330976467 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2076842604243 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2076842604243) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5504258916190566897960060190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2018895989993007839081 : Int) * (-2076842604243 : Int) * (5504258916190566897960060190720000 : Int) = (-4192929205552828067877697911820683 : Int) * 5006094321461720845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E2LogValue.lo) - (1 : Rat))) = N3.frac (-4192929205552828067877697911820683) (5504258916190566897960060190720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4300202278273880389031297024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79949022730000000 : Int) * (756091713101 : Int) * (4300202278273880389031297024 : Int) = (472256199661535060826015625 : Int) * 1001218864292344169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G005082Y * q11EdgeS001G005082E2AtanValue.lo) = N3.frac (472256199661535060826015625) (4300202278273880389031297024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5504258916190566897960060190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4300202278273880389031297024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5504258916190566897960060190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4192929205552828067877697911820683 : Int) * 4300202278273880389031297024 + (472256199661535060826015625 : Int) * 5504258916190566897960060190720000) * (5504258916190566897960060190720000 : Int) = (-3588441269986063190020397911820683 : Int) * 5504258916190566897960060190720000 * 4300202278273880389031297024 := rfl
  have hBridge57 : ((q11EdgeS001G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082E2AtanValue.lo)) = N3.frac (-3588441269986063190020397911820683) (5504258916190566897960060190720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1954661950533 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4153685206085 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4153685206085) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2201703566476226759184024076288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2018895989993007839081 : Int) * (-4153685206085 : Int) * (2201703566476226759184024076288000 : Int) = (-1677171681251657372756436800401577 : Int) * 5006094321461720845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E2LogValue.hi) - (1 : Rat))) = N3.frac (-1677171681251657372756436800401577) (2201703566476226759184024076288000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2150101139136940194515648512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79949022730000000 : Int) * (378045856551 : Int) * (2150101139136940194515648512 : Int) = (236128099831079831283046875 : Int) * 1001218864292344169 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G005082Y * q11EdgeS001G005082E2AtanValue.hi) = N3.frac (236128099831079831283046875) (2150101139136940194515648512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2201703566476226759184024076288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2150101139136940194515648512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2201703566476226759184024076288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1677171681251657372756436800401577 : Int) * 2150101139136940194515648512 + (236128099831079831283046875 : Int) * 2201703566476226759184024076288000) * (2201703566476226759184024076288000 : Int) = (-1435376507024631625522596800401577 : Int) * 2201703566476226759184024076288000 * 2150101139136940194515648512 := rfl
  have hBridge77 : ((q11EdgeS001G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082E2AtanValue.hi)) = N3.frac (-1435376507024631625522596800401577) (2201703566476226759184024076288000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5504258916190566897960060190720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-716814554333 : Int) * 5504258916190566897960060190720000 ≤ (-3588441269986063190020397911820683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1629778166539925775621305235668992 rfl
  have hInt80 : (-3588441269986063190020397911820683 : Int) * 1099511627776 < ((-716814554333 : Int)+1) * 5504258916190566897960060190720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3874480749650641122338754955051007 rfl
  have hBridge81 : (rdn ((q11EdgeS001G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082E2AtanValue.lo))) = N3.frac (-716814554333) 1099511627776 := root129_rdn_cert (-716814554333 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2201703566476226759184024076288000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-716814553848 : Int)-1) * 2201703566476226759184024076288000 < (-1435376507024631625522596800401577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1326780344332106852789762285109247 rfl
  have hInt84 : (-1435376507024631625522596800401577 : Int) * 1099511627776 ≤ (-716814553848 : Int) * 2201703566476226759184024076288000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 874923222144119906394261791178752 rfl
  have hBridge85 : (rup ((q11EdgeS001G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082E2AtanValue.hi))) = N3.frac (-716814553848) 1099511627776 := root129_rup_cert (-716814553848 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G005082E2.g.lo = N3.frac (-716814554333) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-716814554333 : Int) * 1099511627776 = (-716814554333 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082E2AtanValue.lo))) = q11EdgeS001G005082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G005082E2.g.hi = N3.frac (-89601819231) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-716814553848 : Int) * 137438953472 = (-89601819231 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082E2AtanValue.hi))) = q11EdgeS001G005082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G005082E2.l.lo = N3.frac (-977330976467) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-977330976467 : Int) * 1099511627776 = (-977330976467 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E2LogValue.lo) = q11EdgeS001G005082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G005082E2.l.hi = N3.frac (-1954661950533) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1954661950533 : Int) * 2199023255552 = (-1954661950533 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E2LogValue.hi) = q11EdgeS001G005082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G005082E2.a.lo = N3.frac (756091713101) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (756091713101 : Int) * 549755813888 = (756091713101 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G005082E2AtanValue.lo = q11EdgeS001G005082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G005082E2.a.hi = N3.frac (378045856551) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (378045856551 : Int) * 274877906944 = (378045856551 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G005082E2AtanValue.hi = q11EdgeS001G005082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G005082E2_exact : edge (q11EdgeS001G005082X - 2) q11EdgeS001G005082Y = q11EdgeS001G005082E2 := by
  rw [q11EdgeS001G005082E2U_exact]
  exact q11EdgeS001G005082E2AtU_exact

end Li2Lean.P0.Q11Data
end
