/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G012.Coordinates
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
def q11EdgeS003G012082F02U : Rat := ((24680568837508947969221 : Rat) / 5063226162868732645000)
def q11EdgeS003G012082F02LogArgument : Rat := ((610788299746517387665102023567328179963346841 : Rat) / 25636259176358429956649613388488696025000000)
def q11EdgeS003G012082F02AtanArgument : Rat := ((24680568837508947969221 : Rat) / 1287564213350000000000)
theorem q11EdgeS003G012082F02U_exact : q11EdgeS003G012082X + frequencyEdge 2 = q11EdgeS003G012082F02U := by
  have hBridge1 : q11EdgeS003G012082X = N3.frac (12022503430337116356721) (5063226162868732645000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12022503430337116356721 : Int) * 2 + (5 : Int) * 5063226162868732645000) * (5063226162868732645000 : Int) = (24680568837508947969221 : Int) * 5063226162868732645000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G012082X + frequencyEdge 2) = N3.frac (24680568837508947969221) (5063226162868732645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G012082F02U = N3.frac (24680568837508947969221) (5063226162868732645000) := rfl
  have hInt9 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24680568837508947969221 : Int) * 5063226162868732645000 = (24680568837508947969221 : Int) * 5063226162868732645000 := rfl
  have hBridge12 : (q11EdgeS003G012082X + frequencyEdge 2) = q11EdgeS003G012082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G012082F02LogArgument_exact : q11EdgeS003G012082F02U ^ 2 + q11EdgeS003G012082Y ^ 2 = q11EdgeS003G012082F02LogArgument := by
  have hBridge1 : q11EdgeS003G012082F02U = N3.frac (24680568837508947969221) (5063226162868732645000) := rfl
  have hInt2 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24680568837508947969221 : Int) * (24680568837508947969221 : Int) * (25636259176358429956649613388488696025000000 : Int) = (609130478143017783346879523567328179963346841 : Int) * 5063226162868732645000 * 5063226162868732645000 := rfl
  have hBridge6 : (q11EdgeS003G012082F02U * q11EdgeS003G012082F02U) = N3.frac (609130478143017783346879523567328179963346841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F02U ^ 2) = (q11EdgeS003G012082F02U * q11EdgeS003G012082F02U) := pow_two q11EdgeS003G012082F02U
  have hBridge8 : (q11EdgeS003G012082F02U ^ 2) = N3.frac (609130478143017783346879523567328179963346841) (25636259176358429956649613388488696025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt10 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1025450367054337198265984535539547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257512842670000000 : Int) * (257512842670000000 : Int) * (1025450367054337198265984535539547841 : Int) = (66312864139984172728900000000000000 : Int) * 1012645232573746529 * 1012645232573746529 := rfl
  have hBridge14 : (q11EdgeS003G012082Y * q11EdgeS003G012082Y) = N3.frac (66312864139984172728900000000000000) (1025450367054337198265984535539547841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G012082Y ^ 2) = (q11EdgeS003G012082Y * q11EdgeS003G012082Y) := pow_two q11EdgeS003G012082Y
  have hBridge16 : (q11EdgeS003G012082Y ^ 2) = N3.frac (66312864139984172728900000000000000) (1025450367054337198265984535539547841) := hBridge15.trans hBridge14
  have hInt17 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1025450367054337198265984535539547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((609130478143017783346879523567328179963346841 : Int) * 1025450367054337198265984535539547841 + (66312864139984172728900000000000000 : Int) * 25636259176358429956649613388488696025000000) * (25636259176358429956649613388488696025000000 : Int) = (610788299746517387665102023567328179963346841 : Int) * 25636259176358429956649613388488696025000000 * 1025450367054337198265984535539547841 := rfl
  have hBridge21 : ((q11EdgeS003G012082F02U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = N3.frac (610788299746517387665102023567328179963346841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G012082F02LogArgument = N3.frac (610788299746517387665102023567328179963346841) (25636259176358429956649613388488696025000000) := rfl
  have hInt23 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (610788299746517387665102023567328179963346841 : Int) * 25636259176358429956649613388488696025000000 = (610788299746517387665102023567328179963346841 : Int) * 25636259176358429956649613388488696025000000 := rfl
  have hBridge26 : ((q11EdgeS003G012082F02U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = q11EdgeS003G012082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G012082F02AtanArgument_exact : q11EdgeS003G012082F02U / q11EdgeS003G012082Y = q11EdgeS003G012082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G012082F02U = N3.frac (24680568837508947969221) (5063226162868732645000) := rfl
  have hBridge2 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (257512842670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24680568837508947969221 : Int) * 1012645232573746529 * (1287564213350000000000 : Int) = (24680568837508947969221 : Int) * 5063226162868732645000 * (257512842670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G012082F02U / q11EdgeS003G012082Y) = N3.frac (24680568837508947969221) (1287564213350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G012082F02AtanArgument = N3.frac (24680568837508947969221) (1287564213350000000000) := rfl
  have hInt10 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24680568837508947969221 : Int) * 1287564213350000000000 = (24680568837508947969221 : Int) * 1287564213350000000000 := rfl
  have hBridge13 : (q11EdgeS003G012082F02U / q11EdgeS003G012082Y) = q11EdgeS003G012082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G012082F02LogK : Int := 5
def q11EdgeS003G012082F02LogDown : Rat := ((818626697177 : Rat) / 1099511627776)
def q11EdgeS003G012082F02LogUp : Rat := ((409313348589 : Rat) / 549755813888)
def q11EdgeS003G012082F02LogY : Rat := ((-280884930599 : Rat) / 1918138324953)
theorem q11EdgeS003G012082F02LogK_exact : logRed q11EdgeS003G012082F02LogArgument = q11EdgeS003G012082F02LogK := by
  have hBridge1 : q11EdgeS003G012082F02LogArgument = N3.frac (610788299746517387665102023567328179963346841) (25636259176358429956649613388488696025000000) := rfl
  have hInt2 : (25636259176358429956649613388488696025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5221720460410054570606224724494900065094761 : Int) * 610788299746517387665102023567328179963346841 + (-124408391248699376802491711176167188471634855 : Int) * 25636259176358429956649613388488696025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G012082F02LogArgument.num = (610788299746517387665102023567328179963346841 : Int) ∧ q11EdgeS003G012082F02LogArgument.den = (25636259176358429956649613388488696025000000 : Nat) := N3.canonical hInt2 (5221720460410054570606224724494900065094761) (-124408391248699376802491711176167188471634855) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 610788299746517387665102023567328179963346841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (610788299746517387665102023567328179963346841 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 610788299746517387665102023567328179963346841 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25636259176358429956649613388488696025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25636259176358429956649613388488696025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25636259176358429956649613388488696025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (410180146821734879306393814215819136400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (610788299746517387665102023567328179963346841 : Int) * 1 * (410180146821734879306393814215819136400000000 : Int) = (610788299746517387665102023567328179963346841 : Int) * 25636259176358429956649613388488696025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G012082F02LogArgument / pow2z (4 : Int)) = N3.frac (610788299746517387665102023567328179963346841) (410180146821734879306393814215819136400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (410180146821734879306393814215819136400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410180146821734879306393814215819136399999999 rfl
  have hInt41 : (4 : Int) * 410180146821734879306393814215819136400000000 < (610788299746517387665102023567328179963346841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191644311952612645769730813838707994290040522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G012082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G012082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G012082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 610788299746517387665102023567328179963346841 : Int) - (Nat.log2 25636259176358429956649613388488696025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G012082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G012082F02LogDown_exact : rdn (q11EdgeS003G012082F02LogArgument / pow2z q11EdgeS003G012082F02LogK) = q11EdgeS003G012082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G012082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G012082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F02LogArgument = N3.frac (610788299746517387665102023567328179963346841) (25636259176358429956649613388488696025000000) := rfl
  have hInt10 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (820360293643469758612787628431638272800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (610788299746517387665102023567328179963346841 : Int) * 1 * (820360293643469758612787628431638272800000000 : Int) = (610788299746517387665102023567328179963346841 : Int) * 25636259176358429956649613388488696025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F02LogArgument / pow2z q11EdgeS003G012082F02LogK) = N3.frac (610788299746517387665102023567328179963346841) (820360293643469758612787628431638272800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (820360293643469758612787628431638272800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818626697177 : Int) * 820360293643469758612787628431638272800000000 ≤ (610788299746517387665102023567328179963346841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321225011275764381705781689246037279177455616 rfl
  have hInt18 : (610788299746517387665102023567328179963346841 : Int) * 1099511627776 < ((818626697177 : Int)+1) * 820360293643469758612787628431638272800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499135282367705376907005939185600993622544383 rfl
  have hBridge19 : (rdn (q11EdgeS003G012082F02LogArgument / pow2z q11EdgeS003G012082F02LogK)) = N3.frac (818626697177) 1099511627776 := root129_rdn_cert (818626697177 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082F02LogDown = N3.frac (818626697177) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818626697177 : Int) * 1099511627776 = (818626697177 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G012082F02LogArgument / pow2z q11EdgeS003G012082F02LogK)) = q11EdgeS003G012082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082F02LogUp_exact : rup (q11EdgeS003G012082F02LogArgument / pow2z q11EdgeS003G012082F02LogK) = q11EdgeS003G012082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G012082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G012082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F02LogArgument = N3.frac (610788299746517387665102023567328179963346841) (25636259176358429956649613388488696025000000) := rfl
  have hInt10 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (820360293643469758612787628431638272800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (610788299746517387665102023567328179963346841 : Int) * 1 * (820360293643469758612787628431638272800000000 : Int) = (610788299746517387665102023567328179963346841 : Int) * 25636259176358429956649613388488696025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F02LogArgument / pow2z q11EdgeS003G012082F02LogK) = N3.frac (610788299746517387665102023567328179963346841) (820360293643469758612787628431638272800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (820360293643469758612787628431638272800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818626697178 : Int)-1) * 820360293643469758612787628431638272800000000 < (610788299746517387665102023567328179963346841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321225011275764381705781689246037279177455615 rfl
  have hInt18 : (610788299746517387665102023567328179963346841 : Int) * 1099511627776 ≤ (818626697178 : Int) * 820360293643469758612787628431638272800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 499135282367705376907005939185600993622544384 rfl
  have hBridge19 : (rup (q11EdgeS003G012082F02LogArgument / pow2z q11EdgeS003G012082F02LogK)) = N3.frac (818626697178) 1099511627776 := root129_rup_cert (818626697178 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082F02LogUp = N3.frac (409313348589) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818626697178 : Int) * 549755813888 = (409313348589 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G012082F02LogArgument / pow2z q11EdgeS003G012082F02LogK)) = q11EdgeS003G012082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082F02LogY_exact : logCoordinate q11EdgeS003G012082F02LogDown = q11EdgeS003G012082F02LogY := by
  have hBridge1 : q11EdgeS003G012082F02LogDown = N3.frac (818626697177) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((818626697177 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280884930599 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G012082F02LogDown - (1 : Rat)) = N3.frac (-280884930599) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((818626697177 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918138324953 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G012082F02LogDown + (1 : Rat)) = N3.frac (1918138324953) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280884930599 : Int) * 1099511627776 * (1918138324953 : Int) = (-280884930599 : Int) * 1099511627776 * (1918138324953 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G012082F02LogDown - (1 : Rat)) / (q11EdgeS003G012082F02LogDown + (1 : Rat))) = N3.frac (-280884930599) (1918138324953) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G012082F02LogDown = ((q11EdgeS003G012082F02LogDown - (1 : Rat)) / (q11EdgeS003G012082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G012082F02LogDown = N3.frac (-280884930599) (1918138324953) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G012082F02LogY = N3.frac (-280884930599) (1918138324953) := rfl
  have hInt23 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280884930599 : Int) * 1918138324953 = (-280884930599 : Int) * 1918138324953 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G012082F02LogDown = q11EdgeS003G012082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G012082F02LogH0 : Rat := ((4150046017894176197785660284375209986659299878901012611622631045674185839530264498361931241780697712989863842886931464589236 : Rat) / 4120210528592270074705868586800513618984098193551386404205480518430768951558686978597333704691731683331519939278973327155855)
def q11EdgeS003G012082F02LogH1 : Rat := ((378160605414786455075746281662250919488440150301776570847142876923204330184697814026616764277630581 : Rat) / 1119849246340664428584985966365020865767650189126034533268270261133616867769818937639996042633044095)
def q11EdgeS003G012082F02LogH2 : Rat := ((61821917711959452960487640083669469296331785210564509981454049848914048416 : Rat) / 304368508800015804350371252387379028009802325551907243747912590920300121455)
def q11EdgeS003G012082F02LogH3 : Rat := ((16825904236334311867735703278869935782615854663775 : Rat) / 115815825418119793420115290964497714772326850159493)
def q11EdgeS003G012082F02LogH4 : Rat := ((508418124300332744018068 : Rat) / 4496866774465389649663811)
def q11EdgeS003G012082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082F02LogP1 : Rat := ((78896344237605046498801 : Rat) / 3679254633653500622452209)
def q11EdgeS003G012082F02LogP2 : Rat := ((6224633134058675025866956688785385348494437601 : Rat) / 13536914659260755075078410632214018609752488979681)
def q11EdgeS003G012082F02LogP3 : Rat := ((491100798497495586280997191273283300123700064234616618144108615816401 : Rat) / 49805755985457131620969841299752931856149471453948458067840242150594565329)
def q11EdgeS003G012082F02LogP4 : Rat := ((38746057653621122976302974120173359746921639921904952250884987013600980174895808837282635201 : Rat) / 183248058492108724677543158132457959852888212766078378171171497276410032907788553431999352430861761)
def q11EdgeS003G012082F02LogP5 : Rat := ((3056922302490183794438574589448289567692383109081202875253319741746038578385505825656880028252556539780239966894001 : Rat) / 674216268315098739497323950567356774015579704399317775233624084834125828436876051043200060767737911817885080972922908080049)
def q11EdgeS003G012082F02LogP6 : Rat := ((241179994284877763095653004109209250294316945098125193117165615589496994587080589472757739051483070314858908055105916256155060455740592801 : Rat) / 2480613329282898892159311818958230044281365912669169020503905656543883117355243268335957300570827519734048115616893801610932898287062342630448878241)
theorem q11EdgeS003G012082F02LogH6_exact : hsum (q11EdgeS003G012082F02LogY ^ 2) 6 0 = q11EdgeS003G012082F02LogH6 := by
  have hBridge1 : q11EdgeS003G012082F02LogY = N3.frac (-280884930599) (1918138324953) := rfl
  have hInt2 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280884930599 : Int) * (-280884930599 : Int) * (3679254633653500622452209 : Int) = (78896344237605046498801 : Int) * 1918138324953 * 1918138324953 := rfl
  have hBridge6 : (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) = N3.frac (78896344237605046498801) (3679254633653500622452209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F02LogY ^ 2) = (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) := pow_two q11EdgeS003G012082F02LogY
  have hBridge8 : (q11EdgeS003G012082F02LogY ^ 2) = N3.frac (78896344237605046498801) (3679254633653500622452209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G012082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G012082F02LogH5_exact : hsum (q11EdgeS003G012082F02LogY ^ 2) 5 1 = q11EdgeS003G012082F02LogH5 := by
  have hBridge1 : q11EdgeS003G012082F02LogY = N3.frac (-280884930599) (1918138324953) := rfl
  have hInt2 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280884930599 : Int) * (-280884930599 : Int) * (3679254633653500622452209 : Int) = (78896344237605046498801 : Int) * 1918138324953 * 1918138324953 := rfl
  have hBridge6 : (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) = N3.frac (78896344237605046498801) (3679254633653500622452209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F02LogY ^ 2) = (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) := pow_two q11EdgeS003G012082F02LogY
  have hBridge8 : (q11EdgeS003G012082F02LogY ^ 2) = N3.frac (78896344237605046498801) (3679254633653500622452209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78896344237605046498801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3679254633653500622452209 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G012082F02LogY ^ 2) * q11EdgeS003G012082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082F02LogY ^ 2) * q11EdgeS003G012082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082F02LogY ^ 2) * q11EdgeS003G012082F02LogH6)) = q11EdgeS003G012082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F02LogY ^ 2) 5 0 q11EdgeS003G012082F02LogH6 q11EdgeS003G012082F02LogH5 q11EdgeS003G012082F02LogH6_exact hBridge32
theorem q11EdgeS003G012082F02LogH4_exact : hsum (q11EdgeS003G012082F02LogY ^ 2) 4 2 = q11EdgeS003G012082F02LogH4 := by
  have hBridge1 : q11EdgeS003G012082F02LogY = N3.frac (-280884930599) (1918138324953) := rfl
  have hInt2 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280884930599 : Int) * (-280884930599 : Int) * (3679254633653500622452209 : Int) = (78896344237605046498801 : Int) * 1918138324953 * 1918138324953 := rfl
  have hBridge6 : (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) = N3.frac (78896344237605046498801) (3679254633653500622452209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F02LogY ^ 2) = (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) := pow_two q11EdgeS003G012082F02LogY
  have hBridge8 : (q11EdgeS003G012082F02LogY ^ 2) = N3.frac (78896344237605046498801) (3679254633653500622452209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F02LogH4 = N3.frac (508418124300332744018068) (4496866774465389649663811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40471800970188506846974299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78896344237605046498801 : Int) * (1 : Int) * (40471800970188506846974299 : Int) = (78896344237605046498801 : Int) * 3679254633653500622452209 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G012082F02LogY ^ 2) * q11EdgeS003G012082F02LogH5) = N3.frac (78896344237605046498801) (40471800970188506846974299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40471800970188506846974299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4496866774465389649663811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40471800970188506846974299 + (78896344237605046498801 : Int) * 9) * (4496866774465389649663811 : Int) = (508418124300332744018068 : Int) * 9 * 40471800970188506846974299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082F02LogY ^ 2) * q11EdgeS003G012082F02LogH5)) = N3.frac (508418124300332744018068) (4496866774465389649663811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4496866774465389649663811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4496866774465389649663811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (508418124300332744018068 : Int) * 4496866774465389649663811 = (508418124300332744018068 : Int) * 4496866774465389649663811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082F02LogY ^ 2) * q11EdgeS003G012082F02LogH5)) = q11EdgeS003G012082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F02LogY ^ 2) 4 1 q11EdgeS003G012082F02LogH5 q11EdgeS003G012082F02LogH4 q11EdgeS003G012082F02LogH5_exact hBridge32
theorem q11EdgeS003G012082F02LogH3_exact : hsum (q11EdgeS003G012082F02LogY ^ 2) 3 3 = q11EdgeS003G012082F02LogH3 := by
  have hBridge1 : q11EdgeS003G012082F02LogY = N3.frac (-280884930599) (1918138324953) := rfl
  have hInt2 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280884930599 : Int) * (-280884930599 : Int) * (3679254633653500622452209 : Int) = (78896344237605046498801 : Int) * 1918138324953 * 1918138324953 := rfl
  have hBridge6 : (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) = N3.frac (78896344237605046498801) (3679254633653500622452209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F02LogY ^ 2) = (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) := pow_two q11EdgeS003G012082F02LogY
  have hBridge8 : (q11EdgeS003G012082F02LogY ^ 2) = N3.frac (78896344237605046498801) (3679254633653500622452209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F02LogH3 = N3.frac (16825904236334311867735703278869935782615854663775) (115815825418119793420115290964497714772326850159493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F02LogH4 = N3.frac (508418124300332744018068) (4496866774465389649663811) := rfl
  have hInt19 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4496866774465389649663811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16545117916874256202873612994928244967475264308499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78896344237605046498801 : Int) * (508418124300332744018068 : Int) * (16545117916874256202873612994928244967475264308499 : Int) = (40112331351436523551727183420241545020084336468 : Int) * 3679254633653500622452209 * 4496866774465389649663811 := rfl
  have hBridge23 : ((q11EdgeS003G012082F02LogY ^ 2) * q11EdgeS003G012082F02LogH4) = N3.frac (40112331351436523551727183420241545020084336468) (16545117916874256202873612994928244967475264308499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16545117916874256202873612994928244967475264308499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (115815825418119793420115290964497714772326850159493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16545117916874256202873612994928244967475264308499 + (40112331351436523551727183420241545020084336468 : Int) * 7) * (115815825418119793420115290964497714772326850159493 : Int) = (16825904236334311867735703278869935782615854663775 : Int) * 7 * 16545117916874256202873612994928244967475264308499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082F02LogY ^ 2) * q11EdgeS003G012082F02LogH4)) = N3.frac (16825904236334311867735703278869935782615854663775) (115815825418119793420115290964497714772326850159493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (115815825418119793420115290964497714772326850159493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (115815825418119793420115290964497714772326850159493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16825904236334311867735703278869935782615854663775 : Int) * 115815825418119793420115290964497714772326850159493 = (16825904236334311867735703278869935782615854663775 : Int) * 115815825418119793420115290964497714772326850159493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082F02LogY ^ 2) * q11EdgeS003G012082F02LogH4)) = q11EdgeS003G012082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F02LogY ^ 2) 3 2 q11EdgeS003G012082F02LogH4 q11EdgeS003G012082F02LogH3 q11EdgeS003G012082F02LogH4_exact hBridge32
theorem q11EdgeS003G012082F02LogH2_exact : hsum (q11EdgeS003G012082F02LogY ^ 2) 2 4 = q11EdgeS003G012082F02LogH2 := by
  have hBridge1 : q11EdgeS003G012082F02LogY = N3.frac (-280884930599) (1918138324953) := rfl
  have hInt2 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280884930599 : Int) * (-280884930599 : Int) * (3679254633653500622452209 : Int) = (78896344237605046498801 : Int) * 1918138324953 * 1918138324953 := rfl
  have hBridge6 : (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) = N3.frac (78896344237605046498801) (3679254633653500622452209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F02LogY ^ 2) = (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) := pow_two q11EdgeS003G012082F02LogY
  have hBridge8 : (q11EdgeS003G012082F02LogY ^ 2) = N3.frac (78896344237605046498801) (3679254633653500622452209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F02LogH2 = N3.frac (61821917711959452960487640083669469296331785210564509981454049848914048416) (304368508800015804350371252387379028009802325551907243747912590920300121455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F02LogH3 = N3.frac (16825904236334311867735703278869935782615854663775) (115815825418119793420115290964497714772326850159493) := rfl
  have hInt19 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (115815825418119793420115290964497714772326850159493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60873701760003160870074250477475805601960465110381448749582518184060024291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78896344237605046498801 : Int) * (16825904236334311867735703278869935782615854663775 : Int) * (60873701760003160870074250477475805601960465110381448749582518184060024291 : Int) = (189643190391258418082677921238732738874264020036612246374306332970804825 : Int) * 3679254633653500622452209 * 115815825418119793420115290964497714772326850159493 := rfl
  have hBridge23 : ((q11EdgeS003G012082F02LogY ^ 2) * q11EdgeS003G012082F02LogH3) = N3.frac (189643190391258418082677921238732738874264020036612246374306332970804825) (60873701760003160870074250477475805601960465110381448749582518184060024291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60873701760003160870074250477475805601960465110381448749582518184060024291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (304368508800015804350371252387379028009802325551907243747912590920300121455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60873701760003160870074250477475805601960465110381448749582518184060024291 + (189643190391258418082677921238732738874264020036612246374306332970804825 : Int) * 5) * (304368508800015804350371252387379028009802325551907243747912590920300121455 : Int) = (61821917711959452960487640083669469296331785210564509981454049848914048416 : Int) * 5 * 60873701760003160870074250477475805601960465110381448749582518184060024291 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082F02LogY ^ 2) * q11EdgeS003G012082F02LogH3)) = N3.frac (61821917711959452960487640083669469296331785210564509981454049848914048416) (304368508800015804350371252387379028009802325551907243747912590920300121455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (304368508800015804350371252387379028009802325551907243747912590920300121455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (304368508800015804350371252387379028009802325551907243747912590920300121455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61821917711959452960487640083669469296331785210564509981454049848914048416 : Int) * 304368508800015804350371252387379028009802325551907243747912590920300121455 = (61821917711959452960487640083669469296331785210564509981454049848914048416 : Int) * 304368508800015804350371252387379028009802325551907243747912590920300121455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082F02LogY ^ 2) * q11EdgeS003G012082F02LogH3)) = q11EdgeS003G012082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F02LogY ^ 2) 2 3 q11EdgeS003G012082F02LogH3 q11EdgeS003G012082F02LogH2 q11EdgeS003G012082F02LogH3_exact hBridge32
theorem q11EdgeS003G012082F02LogH1_exact : hsum (q11EdgeS003G012082F02LogY ^ 2) 1 5 = q11EdgeS003G012082F02LogH1 := by
  have hBridge1 : q11EdgeS003G012082F02LogY = N3.frac (-280884930599) (1918138324953) := rfl
  have hInt2 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280884930599 : Int) * (-280884930599 : Int) * (3679254633653500622452209 : Int) = (78896344237605046498801 : Int) * 1918138324953 * 1918138324953 := rfl
  have hBridge6 : (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) = N3.frac (78896344237605046498801) (3679254633653500622452209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F02LogY ^ 2) = (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) := pow_two q11EdgeS003G012082F02LogY
  have hBridge8 : (q11EdgeS003G012082F02LogY ^ 2) = N3.frac (78896344237605046498801) (3679254633653500622452209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F02LogH1 = N3.frac (378160605414786455075746281662250919488440150301776570847142876923204330184697814026616764277630581) (1119849246340664428584985966365020865767650189126034533268270261133616867769818937639996042633044095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F02LogH2 = N3.frac (61821917711959452960487640083669469296331785210564509981454049848914048416) (304368508800015804350371252387379028009802325551907243747912590920300121455) := rfl
  have hInt19 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (304368508800015804350371252387379028009802325551907243747912590920300121455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1119849246340664428584985966365020865767650189126034533268270261133616867769818937639996042633044095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78896344237605046498801 : Int) * (61821917711959452960487640083669469296331785210564509981454049848914048416 : Int) * (1119849246340664428584985966365020865767650189126034533268270261133616867769818937639996042633044095 : Int) = (4877523301231645547417626207243964232556753926431726424386123211998707594758168146618083399949216 : Int) * 3679254633653500622452209 * 304368508800015804350371252387379028009802325551907243747912590920300121455 := rfl
  have hBridge23 : ((q11EdgeS003G012082F02LogY ^ 2) * q11EdgeS003G012082F02LogH2) = N3.frac (4877523301231645547417626207243964232556753926431726424386123211998707594758168146618083399949216) (1119849246340664428584985966365020865767650189126034533268270261133616867769818937639996042633044095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1119849246340664428584985966365020865767650189126034533268270261133616867769818937639996042633044095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1119849246340664428584985966365020865767650189126034533268270261133616867769818937639996042633044095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1119849246340664428584985966365020865767650189126034533268270261133616867769818937639996042633044095 + (4877523301231645547417626207243964232556753926431726424386123211998707594758168146618083399949216 : Int) * 3) * (1119849246340664428584985966365020865767650189126034533268270261133616867769818937639996042633044095 : Int) = (378160605414786455075746281662250919488440150301776570847142876923204330184697814026616764277630581 : Int) * 3 * 1119849246340664428584985966365020865767650189126034533268270261133616867769818937639996042633044095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082F02LogY ^ 2) * q11EdgeS003G012082F02LogH2)) = N3.frac (378160605414786455075746281662250919488440150301776570847142876923204330184697814026616764277630581) (1119849246340664428584985966365020865767650189126034533268270261133616867769818937639996042633044095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1119849246340664428584985966365020865767650189126034533268270261133616867769818937639996042633044095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1119849246340664428584985966365020865767650189126034533268270261133616867769818937639996042633044095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (378160605414786455075746281662250919488440150301776570847142876923204330184697814026616764277630581 : Int) * 1119849246340664428584985966365020865767650189126034533268270261133616867769818937639996042633044095 = (378160605414786455075746281662250919488440150301776570847142876923204330184697814026616764277630581 : Int) * 1119849246340664428584985966365020865767650189126034533268270261133616867769818937639996042633044095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082F02LogY ^ 2) * q11EdgeS003G012082F02LogH2)) = q11EdgeS003G012082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F02LogY ^ 2) 1 4 q11EdgeS003G012082F02LogH2 q11EdgeS003G012082F02LogH1 q11EdgeS003G012082F02LogH2_exact hBridge32
theorem q11EdgeS003G012082F02LogH0_exact : hsum (q11EdgeS003G012082F02LogY ^ 2) 0 6 = q11EdgeS003G012082F02LogH0 := by
  have hBridge1 : q11EdgeS003G012082F02LogY = N3.frac (-280884930599) (1918138324953) := rfl
  have hInt2 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280884930599 : Int) * (-280884930599 : Int) * (3679254633653500622452209 : Int) = (78896344237605046498801 : Int) * 1918138324953 * 1918138324953 := rfl
  have hBridge6 : (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) = N3.frac (78896344237605046498801) (3679254633653500622452209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F02LogY ^ 2) = (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) := pow_two q11EdgeS003G012082F02LogY
  have hBridge8 : (q11EdgeS003G012082F02LogY ^ 2) = N3.frac (78896344237605046498801) (3679254633653500622452209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F02LogH0 = N3.frac (4150046017894176197785660284375209986659299878901012611622631045674185839530264498361931241780697712989863842886931464589236) (4120210528592270074705868586800513618984098193551386404205480518430768951558686978597333704691731683331519939278973327155855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F02LogH1 = N3.frac (378160605414786455075746281662250919488440150301776570847142876923204330184697814026616764277630581) (1119849246340664428584985966365020865767650189126034533268270261133616867769818937639996042633044095) := rfl
  have hInt19 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1119849246340664428584985966365020865767650189126034533268270261133616867769818937639996042633044095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4120210528592270074705868586800513618984098193551386404205480518430768951558686978597333704691731683331519939278973327155855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78896344237605046498801 : Int) * (378160605414786455075746281662250919488440150301776570847142876923204330184697814026616764277630581 : Int) * (4120210528592270074705868586800513618984098193551386404205480518430768951558686978597333704691731683331519939278973327155855 : Int) = (29835489301906123079791697574696367675201685349626207417150527243416887971577519764597537088966029658343903607958137433381 : Int) * 3679254633653500622452209 * 1119849246340664428584985966365020865767650189126034533268270261133616867769818937639996042633044095 := rfl
  have hBridge23 : ((q11EdgeS003G012082F02LogY ^ 2) * q11EdgeS003G012082F02LogH1) = N3.frac (29835489301906123079791697574696367675201685349626207417150527243416887971577519764597537088966029658343903607958137433381) (4120210528592270074705868586800513618984098193551386404205480518430768951558686978597333704691731683331519939278973327155855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4120210528592270074705868586800513618984098193551386404205480518430768951558686978597333704691731683331519939278973327155855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4120210528592270074705868586800513618984098193551386404205480518430768951558686978597333704691731683331519939278973327155855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4120210528592270074705868586800513618984098193551386404205480518430768951558686978597333704691731683331519939278973327155855 + (29835489301906123079791697574696367675201685349626207417150527243416887971577519764597537088966029658343903607958137433381 : Int) * 1) * (4120210528592270074705868586800513618984098193551386404205480518430768951558686978597333704691731683331519939278973327155855 : Int) = (4150046017894176197785660284375209986659299878901012611622631045674185839530264498361931241780697712989863842886931464589236 : Int) * 1 * 4120210528592270074705868586800513618984098193551386404205480518430768951558686978597333704691731683331519939278973327155855 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082F02LogY ^ 2) * q11EdgeS003G012082F02LogH1)) = N3.frac (4150046017894176197785660284375209986659299878901012611622631045674185839530264498361931241780697712989863842886931464589236) (4120210528592270074705868586800513618984098193551386404205480518430768951558686978597333704691731683331519939278973327155855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4120210528592270074705868586800513618984098193551386404205480518430768951558686978597333704691731683331519939278973327155855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4120210528592270074705868586800513618984098193551386404205480518430768951558686978597333704691731683331519939278973327155855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4150046017894176197785660284375209986659299878901012611622631045674185839530264498361931241780697712989863842886931464589236 : Int) * 4120210528592270074705868586800513618984098193551386404205480518430768951558686978597333704691731683331519939278973327155855 = (4150046017894176197785660284375209986659299878901012611622631045674185839530264498361931241780697712989863842886931464589236 : Int) * 4120210528592270074705868586800513618984098193551386404205480518430768951558686978597333704691731683331519939278973327155855 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082F02LogY ^ 2) * q11EdgeS003G012082F02LogH1)) = q11EdgeS003G012082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F02LogY ^ 2) 0 5 q11EdgeS003G012082F02LogH1 q11EdgeS003G012082F02LogH0 q11EdgeS003G012082F02LogH1_exact hBridge32
theorem q11EdgeS003G012082F02LogP0_exact : (q11EdgeS003G012082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G012082F02LogP0 := by
  have hBridge1 : q11EdgeS003G012082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G012082F02LogP1_exact : (q11EdgeS003G012082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G012082F02LogP1 := by
  have hBridge1 : q11EdgeS003G012082F02LogP1 = N3.frac (78896344237605046498801) (3679254633653500622452209) := rfl
  have hBridge2 : q11EdgeS003G012082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082F02LogY = N3.frac (-280884930599) (1918138324953) := rfl
  have hInt4 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280884930599 : Int) * (-280884930599 : Int) * (3679254633653500622452209 : Int) = (78896344237605046498801 : Int) * 1918138324953 * 1918138324953 := rfl
  have hBridge8 : (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) = N3.frac (78896344237605046498801) (3679254633653500622452209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F02LogY ^ 2) = (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) := pow_two q11EdgeS003G012082F02LogY
  have hBridge10 : (q11EdgeS003G012082F02LogY ^ 2) = N3.frac (78896344237605046498801) (3679254633653500622452209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78896344237605046498801 : Int) * (3679254633653500622452209 : Int) = (78896344237605046498801 : Int) * 1 * 3679254633653500622452209 := rfl
  have hBridge15 : (q11EdgeS003G012082F02LogP0 * (q11EdgeS003G012082F02LogY ^ 2)) = N3.frac (78896344237605046498801) (3679254633653500622452209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78896344237605046498801 : Int) * 3679254633653500622452209 = (78896344237605046498801 : Int) * 3679254633653500622452209 := rfl
  have hBridge19 : (q11EdgeS003G012082F02LogP0 * (q11EdgeS003G012082F02LogY ^ 2)) = q11EdgeS003G012082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F02LogY ^ 2) 0 q11EdgeS003G012082F02LogP0 q11EdgeS003G012082F02LogP1 q11EdgeS003G012082F02LogP0_exact hBridge19
theorem q11EdgeS003G012082F02LogP2_exact : (q11EdgeS003G012082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G012082F02LogP2 := by
  have hBridge1 : q11EdgeS003G012082F02LogP2 = N3.frac (6224633134058675025866956688785385348494437601) (13536914659260755075078410632214018609752488979681) := rfl
  have hBridge2 : q11EdgeS003G012082F02LogP1 = N3.frac (78896344237605046498801) (3679254633653500622452209) := rfl
  have hBridge3 : q11EdgeS003G012082F02LogY = N3.frac (-280884930599) (1918138324953) := rfl
  have hInt4 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280884930599 : Int) * (-280884930599 : Int) * (3679254633653500622452209 : Int) = (78896344237605046498801 : Int) * 1918138324953 * 1918138324953 := rfl
  have hBridge8 : (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) = N3.frac (78896344237605046498801) (3679254633653500622452209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F02LogY ^ 2) = (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) := pow_two q11EdgeS003G012082F02LogY
  have hBridge10 : (q11EdgeS003G012082F02LogY ^ 2) = N3.frac (78896344237605046498801) (3679254633653500622452209) := hBridge9.trans hBridge8
  have hInt11 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13536914659260755075078410632214018609752488979681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78896344237605046498801 : Int) * (78896344237605046498801 : Int) * (13536914659260755075078410632214018609752488979681 : Int) = (6224633134058675025866956688785385348494437601 : Int) * 3679254633653500622452209 * 3679254633653500622452209 := rfl
  have hBridge15 : (q11EdgeS003G012082F02LogP1 * (q11EdgeS003G012082F02LogY ^ 2)) = N3.frac (6224633134058675025866956688785385348494437601) (13536914659260755075078410632214018609752488979681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13536914659260755075078410632214018609752488979681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13536914659260755075078410632214018609752488979681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6224633134058675025866956688785385348494437601 : Int) * 13536914659260755075078410632214018609752488979681 = (6224633134058675025866956688785385348494437601 : Int) * 13536914659260755075078410632214018609752488979681 := rfl
  have hBridge19 : (q11EdgeS003G012082F02LogP1 * (q11EdgeS003G012082F02LogY ^ 2)) = q11EdgeS003G012082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F02LogY ^ 2) 1 q11EdgeS003G012082F02LogP1 q11EdgeS003G012082F02LogP2 q11EdgeS003G012082F02LogP1_exact hBridge19
theorem q11EdgeS003G012082F02LogP3_exact : (q11EdgeS003G012082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G012082F02LogP3 := by
  have hBridge1 : q11EdgeS003G012082F02LogP3 = N3.frac (491100798497495586280997191273283300123700064234616618144108615816401) (49805755985457131620969841299752931856149471453948458067840242150594565329) := rfl
  have hBridge2 : q11EdgeS003G012082F02LogP2 = N3.frac (6224633134058675025866956688785385348494437601) (13536914659260755075078410632214018609752488979681) := rfl
  have hBridge3 : q11EdgeS003G012082F02LogY = N3.frac (-280884930599) (1918138324953) := rfl
  have hInt4 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280884930599 : Int) * (-280884930599 : Int) * (3679254633653500622452209 : Int) = (78896344237605046498801 : Int) * 1918138324953 * 1918138324953 := rfl
  have hBridge8 : (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) = N3.frac (78896344237605046498801) (3679254633653500622452209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F02LogY ^ 2) = (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) := pow_two q11EdgeS003G012082F02LogY
  have hBridge10 : (q11EdgeS003G012082F02LogY ^ 2) = N3.frac (78896344237605046498801) (3679254633653500622452209) := hBridge9.trans hBridge8
  have hInt11 : (13536914659260755075078410632214018609752488979681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49805755985457131620969841299752931856149471453948458067840242150594565329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6224633134058675025866956688785385348494437601 : Int) * (78896344237605046498801 : Int) * (49805755985457131620969841299752931856149471453948458067840242150594565329 : Int) = (491100798497495586280997191273283300123700064234616618144108615816401 : Int) * 13536914659260755075078410632214018609752488979681 * 3679254633653500622452209 := rfl
  have hBridge15 : (q11EdgeS003G012082F02LogP2 * (q11EdgeS003G012082F02LogY ^ 2)) = N3.frac (491100798497495586280997191273283300123700064234616618144108615816401) (49805755985457131620969841299752931856149471453948458067840242150594565329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49805755985457131620969841299752931856149471453948458067840242150594565329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49805755985457131620969841299752931856149471453948458067840242150594565329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (491100798497495586280997191273283300123700064234616618144108615816401 : Int) * 49805755985457131620969841299752931856149471453948458067840242150594565329 = (491100798497495586280997191273283300123700064234616618144108615816401 : Int) * 49805755985457131620969841299752931856149471453948458067840242150594565329 := rfl
  have hBridge19 : (q11EdgeS003G012082F02LogP2 * (q11EdgeS003G012082F02LogY ^ 2)) = q11EdgeS003G012082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F02LogY ^ 2) 2 q11EdgeS003G012082F02LogP2 q11EdgeS003G012082F02LogP3 q11EdgeS003G012082F02LogP2_exact hBridge19
theorem q11EdgeS003G012082F02LogP4_exact : (q11EdgeS003G012082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G012082F02LogP4 := by
  have hBridge1 : q11EdgeS003G012082F02LogP4 = N3.frac (38746057653621122976302974120173359746921639921904952250884987013600980174895808837282635201) (183248058492108724677543158132457959852888212766078378171171497276410032907788553431999352430861761) := rfl
  have hBridge2 : q11EdgeS003G012082F02LogP3 = N3.frac (491100798497495586280997191273283300123700064234616618144108615816401) (49805755985457131620969841299752931856149471453948458067840242150594565329) := rfl
  have hBridge3 : q11EdgeS003G012082F02LogY = N3.frac (-280884930599) (1918138324953) := rfl
  have hInt4 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280884930599 : Int) * (-280884930599 : Int) * (3679254633653500622452209 : Int) = (78896344237605046498801 : Int) * 1918138324953 * 1918138324953 := rfl
  have hBridge8 : (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) = N3.frac (78896344237605046498801) (3679254633653500622452209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F02LogY ^ 2) = (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) := pow_two q11EdgeS003G012082F02LogY
  have hBridge10 : (q11EdgeS003G012082F02LogY ^ 2) = N3.frac (78896344237605046498801) (3679254633653500622452209) := hBridge9.trans hBridge8
  have hInt11 : (49805755985457131620969841299752931856149471453948458067840242150594565329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183248058492108724677543158132457959852888212766078378171171497276410032907788553431999352430861761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (491100798497495586280997191273283300123700064234616618144108615816401 : Int) * (78896344237605046498801 : Int) * (183248058492108724677543158132457959852888212766078378171171497276410032907788553431999352430861761 : Int) = (38746057653621122976302974120173359746921639921904952250884987013600980174895808837282635201 : Int) * 49805755985457131620969841299752931856149471453948458067840242150594565329 * 3679254633653500622452209 := rfl
  have hBridge15 : (q11EdgeS003G012082F02LogP3 * (q11EdgeS003G012082F02LogY ^ 2)) = N3.frac (38746057653621122976302974120173359746921639921904952250884987013600980174895808837282635201) (183248058492108724677543158132457959852888212766078378171171497276410032907788553431999352430861761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183248058492108724677543158132457959852888212766078378171171497276410032907788553431999352430861761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183248058492108724677543158132457959852888212766078378171171497276410032907788553431999352430861761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38746057653621122976302974120173359746921639921904952250884987013600980174895808837282635201 : Int) * 183248058492108724677543158132457959852888212766078378171171497276410032907788553431999352430861761 = (38746057653621122976302974120173359746921639921904952250884987013600980174895808837282635201 : Int) * 183248058492108724677543158132457959852888212766078378171171497276410032907788553431999352430861761 := rfl
  have hBridge19 : (q11EdgeS003G012082F02LogP3 * (q11EdgeS003G012082F02LogY ^ 2)) = q11EdgeS003G012082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F02LogY ^ 2) 3 q11EdgeS003G012082F02LogP3 q11EdgeS003G012082F02LogP4 q11EdgeS003G012082F02LogP3_exact hBridge19
theorem q11EdgeS003G012082F02LogP5_exact : (q11EdgeS003G012082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G012082F02LogP5 := by
  have hBridge1 : q11EdgeS003G012082F02LogP5 = N3.frac (3056922302490183794438574589448289567692383109081202875253319741746038578385505825656880028252556539780239966894001) (674216268315098739497323950567356774015579704399317775233624084834125828436876051043200060767737911817885080972922908080049) := rfl
  have hBridge2 : q11EdgeS003G012082F02LogP4 = N3.frac (38746057653621122976302974120173359746921639921904952250884987013600980174895808837282635201) (183248058492108724677543158132457959852888212766078378171171497276410032907788553431999352430861761) := rfl
  have hBridge3 : q11EdgeS003G012082F02LogY = N3.frac (-280884930599) (1918138324953) := rfl
  have hInt4 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280884930599 : Int) * (-280884930599 : Int) * (3679254633653500622452209 : Int) = (78896344237605046498801 : Int) * 1918138324953 * 1918138324953 := rfl
  have hBridge8 : (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) = N3.frac (78896344237605046498801) (3679254633653500622452209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F02LogY ^ 2) = (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) := pow_two q11EdgeS003G012082F02LogY
  have hBridge10 : (q11EdgeS003G012082F02LogY ^ 2) = N3.frac (78896344237605046498801) (3679254633653500622452209) := hBridge9.trans hBridge8
  have hInt11 : (183248058492108724677543158132457959852888212766078378171171497276410032907788553431999352430861761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (674216268315098739497323950567356774015579704399317775233624084834125828436876051043200060767737911817885080972922908080049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38746057653621122976302974120173359746921639921904952250884987013600980174895808837282635201 : Int) * (78896344237605046498801 : Int) * (674216268315098739497323950567356774015579704399317775233624084834125828436876051043200060767737911817885080972922908080049 : Int) = (3056922302490183794438574589448289567692383109081202875253319741746038578385505825656880028252556539780239966894001 : Int) * 183248058492108724677543158132457959852888212766078378171171497276410032907788553431999352430861761 * 3679254633653500622452209 := rfl
  have hBridge15 : (q11EdgeS003G012082F02LogP4 * (q11EdgeS003G012082F02LogY ^ 2)) = N3.frac (3056922302490183794438574589448289567692383109081202875253319741746038578385505825656880028252556539780239966894001) (674216268315098739497323950567356774015579704399317775233624084834125828436876051043200060767737911817885080972922908080049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (674216268315098739497323950567356774015579704399317775233624084834125828436876051043200060767737911817885080972922908080049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (674216268315098739497323950567356774015579704399317775233624084834125828436876051043200060767737911817885080972922908080049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3056922302490183794438574589448289567692383109081202875253319741746038578385505825656880028252556539780239966894001 : Int) * 674216268315098739497323950567356774015579704399317775233624084834125828436876051043200060767737911817885080972922908080049 = (3056922302490183794438574589448289567692383109081202875253319741746038578385505825656880028252556539780239966894001 : Int) * 674216268315098739497323950567356774015579704399317775233624084834125828436876051043200060767737911817885080972922908080049 := rfl
  have hBridge19 : (q11EdgeS003G012082F02LogP4 * (q11EdgeS003G012082F02LogY ^ 2)) = q11EdgeS003G012082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F02LogY ^ 2) 4 q11EdgeS003G012082F02LogP4 q11EdgeS003G012082F02LogP5 q11EdgeS003G012082F02LogP4_exact hBridge19
theorem q11EdgeS003G012082F02LogP6_exact : (q11EdgeS003G012082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G012082F02LogP6 := by
  have hBridge1 : q11EdgeS003G012082F02LogP6 = N3.frac (241179994284877763095653004109209250294316945098125193117165615589496994587080589472757739051483070314858908055105916256155060455740592801) (2480613329282898892159311818958230044281365912669169020503905656543883117355243268335957300570827519734048115616893801610932898287062342630448878241) := rfl
  have hBridge2 : q11EdgeS003G012082F02LogP5 = N3.frac (3056922302490183794438574589448289567692383109081202875253319741746038578385505825656880028252556539780239966894001) (674216268315098739497323950567356774015579704399317775233624084834125828436876051043200060767737911817885080972922908080049) := rfl
  have hBridge3 : q11EdgeS003G012082F02LogY = N3.frac (-280884930599) (1918138324953) := rfl
  have hInt4 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280884930599 : Int) * (-280884930599 : Int) * (3679254633653500622452209 : Int) = (78896344237605046498801 : Int) * 1918138324953 * 1918138324953 := rfl
  have hBridge8 : (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) = N3.frac (78896344237605046498801) (3679254633653500622452209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F02LogY ^ 2) = (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) := pow_two q11EdgeS003G012082F02LogY
  have hBridge10 : (q11EdgeS003G012082F02LogY ^ 2) = N3.frac (78896344237605046498801) (3679254633653500622452209) := hBridge9.trans hBridge8
  have hInt11 : (674216268315098739497323950567356774015579704399317775233624084834125828436876051043200060767737911817885080972922908080049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2480613329282898892159311818958230044281365912669169020503905656543883117355243268335957300570827519734048115616893801610932898287062342630448878241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3056922302490183794438574589448289567692383109081202875253319741746038578385505825656880028252556539780239966894001 : Int) * (78896344237605046498801 : Int) * (2480613329282898892159311818958230044281365912669169020503905656543883117355243268335957300570827519734048115616893801610932898287062342630448878241 : Int) = (241179994284877763095653004109209250294316945098125193117165615589496994587080589472757739051483070314858908055105916256155060455740592801 : Int) * 674216268315098739497323950567356774015579704399317775233624084834125828436876051043200060767737911817885080972922908080049 * 3679254633653500622452209 := rfl
  have hBridge15 : (q11EdgeS003G012082F02LogP5 * (q11EdgeS003G012082F02LogY ^ 2)) = N3.frac (241179994284877763095653004109209250294316945098125193117165615589496994587080589472757739051483070314858908055105916256155060455740592801) (2480613329282898892159311818958230044281365912669169020503905656543883117355243268335957300570827519734048115616893801610932898287062342630448878241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2480613329282898892159311818958230044281365912669169020503905656543883117355243268335957300570827519734048115616893801610932898287062342630448878241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2480613329282898892159311818958230044281365912669169020503905656543883117355243268335957300570827519734048115616893801610932898287062342630448878241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (241179994284877763095653004109209250294316945098125193117165615589496994587080589472757739051483070314858908055105916256155060455740592801 : Int) * 2480613329282898892159311818958230044281365912669169020503905656543883117355243268335957300570827519734048115616893801610932898287062342630448878241 = (241179994284877763095653004109209250294316945098125193117165615589496994587080589472757739051483070314858908055105916256155060455740592801 : Int) * 2480613329282898892159311818958230044281365912669169020503905656543883117355243268335957300570827519734048115616893801610932898287062342630448878241 := rfl
  have hBridge19 : (q11EdgeS003G012082F02LogP5 * (q11EdgeS003G012082F02LogY ^ 2)) = q11EdgeS003G012082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F02LogY ^ 2) 5 q11EdgeS003G012082F02LogP5 q11EdgeS003G012082F02LogP6 q11EdgeS003G012082F02LogP5_exact hBridge19
def q11EdgeS003G012082F02LogPositive : QI := ⟨((1743134230403 : Rat) / 549755813888), ((3486268460873 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G012082F02LogPositive_exact : logPos q11EdgeS003G012082F02LogArgument q11EdgeS003G012082F02LogK = q11EdgeS003G012082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G012082F02LogArgument q11EdgeS003G012082F02LogK q11EdgeS003G012082F02LogDown q11EdgeS003G012082F02LogUp q11EdgeS003G012082F02LogY q11EdgeS003G012082F02LogH0 q11EdgeS003G012082F02LogP6 q11EdgeS003G012082F02LogPositive
    q11EdgeS003G012082F02LogDown_exact q11EdgeS003G012082F02LogUp_exact q11EdgeS003G012082F02LogY_exact q11EdgeS003G012082F02LogH0_exact q11EdgeS003G012082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F02LogDown = N3.frac (818626697177) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G012082F02LogUp = N3.frac (409313348589) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G012082F02LogY = N3.frac (-280884930599) (1918138324953) := rfl
  have hBridge7 : q11EdgeS003G012082F02LogH0 = N3.frac (4150046017894176197785660284375209986659299878901012611622631045674185839530264498361931241780697712989863842886931464589236) (4120210528592270074705868586800513618984098193551386404205480518430768951558686978597333704691731683331519939278973327155855) := rfl
  have hBridge8 : q11EdgeS003G012082F02LogP6 = N3.frac (241179994284877763095653004109209250294316945098125193117165615589496994587080589472757739051483070314858908055105916256155060455740592801) (2480613329282898892159311818958230044281365912669169020503905656543883117355243268335957300570827519734048115616893801610932898287062342630448878241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (818626697177 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818626697176 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G012082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918138324953 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918138324952 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280884930599 : Int) * 1 < (0 : Int) * 1918138324953 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280884930598 rfl
  have hBridge16 : q11EdgeS003G012082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G012082F02LogY) = N3.frac (280884930599) (1918138324953) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280884930599) (1918138324953))
  have hInt18 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4120210528592270074705868586800513618984098193551386404205480518430768951558686978597333704691731683331519939278973327155855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7903133721767691634200102945244478478678222170521929503693558196445269200838539839602742233789368168294440686916090168324296977266549815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280884930599 : Int) * (4150046017894176197785660284375209986659299878901012611622631045674185839530264498361931241780697712989863842886931464589236 : Int) * (7903133721767691634200102945244478478678222170521929503693558196445269200838539839602742233789368168294440686916090168324296977266549815 : Int) = (-1165685387718861993441302886454121461178849162343040031806446462041976488702286894382504606031181166290955926299755184235216979902432364 : Int) * 1918138324953 * 4120210528592270074705868586800513618984098193551386404205480518430768951558686978597333704691731683331519939278973327155855 := rfl
  have hBridge22 : (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogH0) = N3.frac (-1165685387718861993441302886454121461178849162343040031806446462041976488702286894382504606031181166290955926299755184235216979902432364) (7903133721767691634200102945244478478678222170521929503693558196445269200838539839602742233789368168294440686916090168324296977266549815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7903133721767691634200102945244478478678222170521929503693558196445269200838539839602742233789368168294440686916090168324296977266549815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7903133721767691634200102945244478478678222170521929503693558196445269200838539839602742233789368168294440686916090168324296977266549815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1165685387718861993441302886454121461178849162343040031806446462041976488702286894382504606031181166290955926299755184235216979902432364 : Int) * (7903133721767691634200102945244478478678222170521929503693558196445269200838539839602742233789368168294440686916090168324296977266549815 : Int) = (-2331370775437723986882605772908242922357698324686080063612892924083952977404573788765009212062362332581911852599510368470433959804864728 : Int) * 1 * 7903133721767691634200102945244478478678222170521929503693558196445269200838539839602742233789368168294440686916090168324296977266549815 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogH0)) = N3.frac (-2331370775437723986882605772908242922357698324686080063612892924083952977404573788765009212062362332581911852599510368470433959804864728) (7903133721767691634200102945244478478678222170521929503693558196445269200838539839602742233789368168294440686916090168324296977266549815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2480613329282898892159311818958230044281365912669169020503905656543883117355243268335957300570827519734048115616893801610932898287062342630448878241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4758159496286784305674521757637754966611498228358111946235801308037425685862002246177762240176658649439742604531294756890883122532027284844253375203689589047673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280884930599 : Int) * (241179994284877763095653004109209250294316945098125193117165615589496994587080589472757739051483070314858908055105916256155060455740592801 : Int) * (4758159496286784305674521757637754966611498228358111946235801308037425685862002246177762240176658649439742604531294756890883122532027284844253375203689589047673 : Int) = (67743825956575107122320857457801102085688035447996588113728536410444975797911210036075567534615974293412581467535347355204420062693345720056004017799 : Int) * 1918138324953 * 2480613329282898892159311818958230044281365912669169020503905656543883117355243268335957300570827519734048115616893801610932898287062342630448878241 := rfl
  have hBridge32 : ((-q11EdgeS003G012082F02LogY) * q11EdgeS003G012082F02LogP6) = N3.frac (67743825956575107122320857457801102085688035447996588113728536410444975797911210036075567534615974293412581467535347355204420062693345720056004017799) (4758159496286784305674521757637754966611498228358111946235801308037425685862002246177762240176658649439742604531294756890883122532027284844253375203689589047673) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918138324953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280884930599 : Int) * (-280884930599 : Int) * (3679254633653500622452209 : Int) = (78896344237605046498801 : Int) * 1918138324953 * 1918138324953 := rfl
  have hBridge37 : (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) = N3.frac (78896344237605046498801) (3679254633653500622452209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G012082F02LogY ^ 2) = (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogY) := pow_two q11EdgeS003G012082F02LogY
  have hBridge39 : (q11EdgeS003G012082F02LogY ^ 2) = N3.frac (78896344237605046498801) (3679254633653500622452209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3679254633653500622452209 - (78896344237605046498801 : Int) * 1) * (3679254633653500622452209 : Int) = (3600358289415895575953408 : Int) * 1 * 3679254633653500622452209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G012082F02LogY ^ 2)) = N3.frac (3600358289415895575953408) (3679254633653500622452209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4758159496286784305674521757637754966611498228358111946235801308037425685862002246177762240176658649439742604531294756890883122532027284844253375203689589047673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3679254633653500622452209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4656127583050135635050128074697478844094201843097484959762733392619821030657369255799189222906379921486836243921169012971831752607977971947179705085378875621376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3600358289415895575953408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (67743825956575107122320857457801102085688035447996588113728536410444975797911210036075567534615974293412581467535347355204420062693345720056004017799 : Int) * 3679254633653500622452209 * (4656127583050135635050128074697478844094201843097484959762733392619821030657369255799189222906379921486836243921169012971831752607977971947179705085378875621376 : Int) = (67743825956575107122320857457801102085688035447996588113728536410444975797911210036075567534615974293412581467535347355204420062693345720056004017799 : Int) * 4758159496286784305674521757637754966611498228358111946235801308037425685862002246177762240176658649439742604531294756890883122532027284844253375203689589047673 * (3600358289415895575953408 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G012082F02LogY) * q11EdgeS003G012082F02LogP6) / ((1 : Rat) - (q11EdgeS003G012082F02LogY ^ 2))) = N3.frac (67743825956575107122320857457801102085688035447996588113728536410444975797911210036075567534615974293412581467535347355204420062693345720056004017799) (4656127583050135635050128074697478844094201843097484959762733392619821030657369255799189222906379921486836243921169012971831752607977971947179705085378875621376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4656127583050135635050128074697478844094201843097484959762733392619821030657369255799189222906379921486836243921169012971831752607977971947179705085378875621376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2328063791525067817525064037348739422047100921548742479881366696309910515328684627899594611453189960743418121960584506485915876303988985973589852542689437810688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (67743825956575107122320857457801102085688035447996588113728536410444975797911210036075567534615974293412581467535347355204420062693345720056004017799 : Int) * (2328063791525067817525064037348739422047100921548742479881366696309910515328684627899594611453189960743418121960584506485915876303988985973589852542689437810688 : Int) = (67743825956575107122320857457801102085688035447996588113728536410444975797911210036075567534615974293412581467535347355204420062693345720056004017799 : Int) * 1 * 4656127583050135635050128074697478844094201843097484959762733392619821030657369255799189222906379921486836243921169012971831752607977971947179705085378875621376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G012082F02LogY) * q11EdgeS003G012082F02LogP6) / ((1 : Rat) - (q11EdgeS003G012082F02LogY ^ 2)))) = N3.frac (67743825956575107122320857457801102085688035447996588113728536410444975797911210036075567534615974293412581467535347355204420062693345720056004017799) (2328063791525067817525064037348739422047100921548742479881366696309910515328684627899594611453189960743418121960584506485915876303988985973589852542689437810688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G012082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G012082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G012082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G012082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((409313348589 : Int) * 1099511627776 - (818626697177 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G012082F02LogUp - q11EdgeS003G012082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818626697177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (818626697177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (818626697177 : Int) = (1 : Int) * 1099511627776 * (818626697177 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G012082F02LogUp - q11EdgeS003G012082F02LogDown) / q11EdgeS003G012082F02LogDown) = N3.frac (1) (818626697177) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7903133721767691634200102945244478478678222170521929503693558196445269200838539839602742233789368168294440686916090168324296977266549815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2328063791525067817525064037348739422047100921548742479881366696309910515328684627899594611453189960743418121960584506485915876303988985973589852542689437810688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (128043508533878729963878522054180668212590550685180836393475168297045078343077654534477703629925447840887996707832147856725373196719394228547441889847919079587840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2331370775437723986882605772908242922357698324686080063612892924083952977404573788765009212062362332581911852599510368470433959804864728 : Int) * 2328063791525067817525064037348739422047100921548742479881366696309910515328684627899594611453189960743418121960584506485915876303988985973589852542689437810688 - (67743825956575107122320857457801102085688035447996588113728536410444975797911210036075567534615974293412581467535347355204420062693345720056004017799 : Int) * 7903133721767691634200102945244478478678222170521929503693558196445269200838539839602742233789368168294440686916090168324296977266549815) * (128043508533878729963878522054180668212590550685180836393475168297045078343077654534477703629925447840887996707832147856725373196719394228547441889847919079587840 : Int) = (-37771965440447193206565027622749780362276552580082497667833061646508875812095670879390696493183152453235147175617179017735312430678663486530058499295948038647553 : Int) * 7903133721767691634200102945244478478678222170521929503693558196445269200838539839602742233789368168294440686916090168324296977266549815 * 2328063791525067817525064037348739422047100921548742479881366696309910515328684627899594611453189960743418121960584506485915876303988985973589852542689437810688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082F02LogY) * q11EdgeS003G012082F02LogP6) / ((1 : Rat) - (q11EdgeS003G012082F02LogY ^ 2))))) = N3.frac (-37771965440447193206565027622749780362276552580082497667833061646508875812095670879390696493183152453235147175617179017735312430678663486530058499295948038647553) (128043508533878729963878522054180668212590550685180836393475168297045078343077654534477703629925447840887996707832147856725373196719394228547441889847919079587840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G012082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (128043508533878729963878522054180668212590550685180836393475168297045078343077654534477703629925447840887996707832147856725373196719394228547441889847919079587840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2442236109426092719342775765498746265651522649482361533994201055470372740613511171998552391623028714006195005566256482252604927000415691920231664463957196800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37771965440447193206565027622749780362276552580082497667833061646508875812095670879390696493183152453235147175617179017735312430678663486530058499295948038647553 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 128043508533878729963878522054180668212590550685180836393475168297045078343077654534477703629925447840887996707832147856725373196719394228547441889847919079587840) * (2442236109426092719342775765498746265651522649482361533994201055470372740613511171998552391623028714006195005566256482252604927000415691920231664463957196800000000000000000000 : Int) = (7743702301137151670453252732911313016380913056066751216998679711033223218532492632419673604363318266300945580546190767030098281722229303603340411465794324362727788771113483203 : Int) * 128043508533878729963878522054180668212590550685180836393475168297045078343077654534477703629925447840887996707832147856725373196719394228547441889847919079587840 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082F02LogY) * q11EdgeS003G012082F02LogP6) / ((1 : Rat) - (q11EdgeS003G012082F02LogY ^ 2))))) + ((q11EdgeS003G012082F02LogK : Rat) * L2.lo)) = N3.frac (7743702301137151670453252732911313016380913056066751216998679711033223218532492632419673604363318266300945580546190767030098281722229303603340411465794324362727788771113483203) (2442236109426092719342775765498746265651522649482361533994201055470372740613511171998552391623028714006195005566256482252604927000415691920231664463957196800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7903133721767691634200102945244478478678222170521929503693558196445269200838539839602742233789368168294440686916090168324296977266549815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2328063791525067817525064037348739422047100921548742479881366696309910515328684627899594611453189960743418121960584506485915876303988985973589852542689437810688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (128043508533878729963878522054180668212590550685180836393475168297045078343077654534477703629925447840887996707832147856725373196719394228547441889847919079587840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2331370775437723986882605772908242922357698324686080063612892924083952977404573788765009212062362332581911852599510368470433959804864728 : Int) * 2328063791525067817525064037348739422047100921548742479881366696309910515328684627899594611453189960743418121960584506485915876303988985973589852542689437810688 + (67743825956575107122320857457801102085688035447996588113728536410444975797911210036075567534615974293412581467535347355204420062693345720056004017799 : Int) * 7903133721767691634200102945244478478678222170521929503693558196445269200838539839602742233789368168294440686916090168324296977266549815) * (128043508533878729963878522054180668212590550685180836393475168297045078343077654534477703629925447840887996707832147856725373196719394228547441889847919079587840 : Int) = (-37771965432995372351341765839294486041918431350656813768553436953998736806946723541620463389214840024427390003341795056306424221606177279633790470089787596689663 : Int) * 7903133721767691634200102945244478478678222170521929503693558196445269200838539839602742233789368168294440686916090168324296977266549815 * 2328063791525067817525064037348739422047100921548742479881366696309910515328684627899594611453189960743418121960584506485915876303988985973589852542689437810688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082F02LogY) * q11EdgeS003G012082F02LogP6) / ((1 : Rat) - (q11EdgeS003G012082F02LogY ^ 2))))) = N3.frac (-37771965432995372351341765839294486041918431350656813768553436953998736806946723541620463389214840024427390003341795056306424221606177279633790470089787596689663) (128043508533878729963878522054180668212590550685180836393475168297045078343077654534477703629925447840887996707832147856725373196719394228547441889847919079587840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (128043508533878729963878522054180668212590550685180836393475168297045078343077654534477703629925447840887996707832147856725373196719394228547441889847919079587840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818626697177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (128043508533878729963878522054180668212590550685180836393475168297045078343077654534477703629925447840887996707832147856725373196719394228547441889847919079587840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-37771965432995372351341765839294486041918431350656813768553436953998736806946723541620463389214840024427390003341795056306424221606177279633790470089787596689663 : Int) * 818626697177 + (1 : Int) * 128043508533878729963878522054180668212590550685180836393475168297045078343077654534477703629925447840887996707832147856725373196719394228547441889847919079587840) * (128043508533878729963878522054180668212590550685180836393475168297045078343077654534477703629925447840887996707832147856725373196719394228547441889847919079587840 : Int) = (-37771965432838959777728626388463269332579845840710195309536054860060749175363262896734110360357300557299382373559803416426617531649180202766737218315518846783743 : Int) * 128043508533878729963878522054180668212590550685180836393475168297045078343077654534477703629925447840887996707832147856725373196719394228547441889847919079587840 * 818626697177 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082F02LogY) * q11EdgeS003G012082F02LogP6) / ((1 : Rat) - (q11EdgeS003G012082F02LogY ^ 2))))) + ((q11EdgeS003G012082F02LogUp - q11EdgeS003G012082F02LogDown) / q11EdgeS003G012082F02LogDown)) = N3.frac (-37771965432838959777728626388463269332579845840710195309536054860060749175363262896734110360357300557299382373559803416426617531649180202766737218315518846783743) (128043508533878729963878522054180668212590550685180836393475168297045078343077654534477703629925447840887996707832147856725373196719394228547441889847919079587840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G012082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (128043508533878729963878522054180668212590550685180836393475168297045078343077654534477703629925447840887996707832147856725373196719394228547441889847919079587840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2442236109426092719342775765498746265651522649482361533994201055470372740613511171998552391623028714006195005566256482252604927000415691920231664463957196800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-37771965432838959777728626388463269332579845840710195309536054860060749175363262896734110360357300557299382373559803416426617531649180202766737218315518846783743 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 128043508533878729963878522054180668212590550685180836393475168297045078343077654534477703629925447840887996707832147856725373196719394228547441889847919079587840) * (2442236109426092719342775765498746265651522649482361533994201055470372740613511171998552391623028714006195005566256482252604927000415691920231664463957196800000000000000000000 : Int) = (7743702301282267206751558602527934123091654086753000105002218978380063711137697859778335475787826173569625262709562861003508599764386362758746374351918480609037969615405925437 : Int) * 128043508533878729963878522054180668212590550685180836393475168297045078343077654534477703629925447840887996707832147856725373196719394228547441889847919079587840 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082F02LogY) * q11EdgeS003G012082F02LogP6) / ((1 : Rat) - (q11EdgeS003G012082F02LogY ^ 2))))) + ((q11EdgeS003G012082F02LogUp - q11EdgeS003G012082F02LogDown) / q11EdgeS003G012082F02LogDown)) + ((q11EdgeS003G012082F02LogK : Rat) * L2.hi)) = N3.frac (7743702301282267206751558602527934123091654086753000105002218978380063711137697859778335475787826173569625262709562861003508599764386362758746374351918480609037969615405925437) (2442236109426092719342775765498746265651522649482361533994201055470372740613511171998552391623028714006195005566256482252604927000415691920231664463957196800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2442236109426092719342775765498746265651522649482361533994201055470372740613511171998552391623028714006195005566256482252604927000415691920231664463957196800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3486268460806 : Int) * 2442236109426092719342775765498746265651522649482361533994201055470372740613511171998552391623028714006195005566256482252604927000415691920231664463957196800000000000000000000 ≤ (7743702301137151670453252732911313016380913056066751216998679711033223218532492632419673604363318266300945580546190767030098281722229303603340411465794324362727788771113483203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2328516330471624176325799610760012751964784950262971336607567070853266487804181096366640122987885550177940579276320383917765495520182640093628173082536274516080604551764246528 rfl
  have hInt115 : (7743702301137151670453252732911313016380913056066751216998679711033223218532492632419673604363318266300945580546190767030098281722229303603340411465794324362727788771113483203 : Int) * 1099511627776 < ((3486268460806 : Int)+1) * 2442236109426092719342775765498746265651522649482361533994201055470372740613511171998552391623028714006195005566256482252604927000415691920231664463957196800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113719778954468543016976154738733513686737699219390197386633984617106252809330075631912268635143163828254426289936098334839431480233051826603491381420922283919395448235753471 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082F02LogY) * q11EdgeS003G012082F02LogP6) / ((1 : Rat) - (q11EdgeS003G012082F02LogY ^ 2))))) + ((q11EdgeS003G012082F02LogK : Rat) * L2.lo))) = N3.frac (3486268460806) 1099511627776 := root129_rdn_cert (3486268460806 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2442236109426092719342775765498746265651522649482361533994201055470372740613511171998552391623028714006195005566256482252604927000415691920231664463957196800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3486268460873 : Int)-1) * 2442236109426092719342775765498746265651522649482361533994201055470372740613511171998552391623028714006195005566256482252604927000415691920231664463957196800000000000000000000 < (7743702301282267206751558602527934123091654086753000105002218978380063711137697859778335475787826173569625262709562861003508599764386362758746374351918480609037969615405925437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 697152639287004913008893192408227051993771272668488782649332204787556070978926967609291296637249943556634421781411007731809815702280976377352276476426219624997764231554138111 rfl
  have hInt119 : (7743702301282267206751558602527934123091654086753000105002218978380063711137697859778335475787826173569625262709562861003508599764386362758746374351918480609037969615405925437 : Int) * 1099511627776 ≤ (3486268460873 : Int) * 2442236109426092719342775765498746265651522649482361533994201055470372740613511171998552391623028714006195005566256482252604927000415691920231664463957196800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1745083470139087806333882573090519213657751376813872751344868850682816669634584204389261094985778770449560583784845474520795111298134715542879387987530977175002235768445861888 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082F02LogY) * q11EdgeS003G012082F02LogP6) / ((1 : Rat) - (q11EdgeS003G012082F02LogY ^ 2))))) + ((q11EdgeS003G012082F02LogUp - q11EdgeS003G012082F02LogDown) / q11EdgeS003G012082F02LogDown)) + ((q11EdgeS003G012082F02LogK : Rat) * L2.hi))) = N3.frac (3486268460873) 1099511627776 := root129_rup_cert (3486268460873 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G012082F02LogPositive.lo = N3.frac (1743134230403) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G012082F02LogPositive.hi = N3.frac (3486268460873) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3486268460806 : Int) * 549755813888 = (1743134230403 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082F02LogY) * q11EdgeS003G012082F02LogP6) / ((1 : Rat) - (q11EdgeS003G012082F02LogY ^ 2))))) + ((q11EdgeS003G012082F02LogK : Rat) * L2.lo))) = q11EdgeS003G012082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3486268460873 : Int) * 1099511627776 = (3486268460873 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G012082F02LogY * q11EdgeS003G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082F02LogY) * q11EdgeS003G012082F02LogP6) / ((1 : Rat) - (q11EdgeS003G012082F02LogY ^ 2))))) + ((q11EdgeS003G012082F02LogUp - q11EdgeS003G012082F02LogDown) / q11EdgeS003G012082F02LogDown)) + ((q11EdgeS003G012082F02LogK : Rat) * L2.hi))) = q11EdgeS003G012082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G012082F02LogValue : QI := ⟨((1743134230403 : Rat) / 549755813888), ((3486268460873 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G012082F02LogValue_exact : logI q11EdgeS003G012082F02LogArgument = q11EdgeS003G012082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G012082F02LogArgument q11EdgeS003G012082F02LogK q11EdgeS003G012082F02LogPositive q11EdgeS003G012082F02LogValue q11EdgeS003G012082F02LogK_exact q11EdgeS003G012082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F02LogArgument = N3.frac (610788299746517387665102023567328179963346841) (25636259176358429956649613388488696025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25636259176358429956649613388488696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25636259176358429956649613388488696024999999 rfl
  have hInt7 : (0 : Int) * 25636259176358429956649613388488696025000000 < (610788299746517387665102023567328179963346841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 610788299746517387665102023567328179963346840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G012082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082F02LogPositive.lo = N3.frac (1743134230403) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G012082F02LogPositive.hi = N3.frac (3486268460873) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G012082F02LogValue.lo = N3.frac (1743134230403) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G012082F02LogValue.hi = N3.frac (3486268460873) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1743134230403 : Int) * 549755813888 = (1743134230403 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G012082F02LogPositive.lo = q11EdgeS003G012082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3486268460873 : Int) * 1099511627776 = (3486268460873 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G012082F02LogPositive.hi = q11EdgeS003G012082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G012082F02AtanMagnitude : Rat := ((24680568837508947969221 : Rat) / 1287564213350000000000)
def q11EdgeS003G012082F02AtanReduced : Rat := ((1287564213350000000000 : Rat) / 24680568837508947969221)
def q11EdgeS003G012082F02AtanRatio : Rat := ((1287564213350000000000 : Rat) / 24680568837508947969221)
def q11EdgeS003G012082F02AtanDown : Rat := ((57360583275 : Rat) / 1099511627776)
def q11EdgeS003G012082F02AtanUp : Rat := ((14340145819 : Rat) / 274877906944)
def q11EdgeS003G012082F02AtanIndex : Nat := 0
theorem q11EdgeS003G012082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G012082F02AtanArgument = q11EdgeS003G012082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G012082F02AtanArgument = N3.frac (24680568837508947969221) (1287564213350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt5 : (0 : Int) * 1287564213350000000000 ≤ (24680568837508947969221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24680568837508947969221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G012082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G012082F02AtanMagnitude = N3.frac (24680568837508947969221) (1287564213350000000000) := rfl
  have hInt8 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24680568837508947969221 : Int) * 1287564213350000000000 = (24680568837508947969221 : Int) * 1287564213350000000000 := rfl
  have hBridge11 : q11EdgeS003G012082F02AtanArgument = q11EdgeS003G012082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G012082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G012082F02AtanMagnitude = q11EdgeS003G012082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G012082F02AtanMagnitude = N3.frac (24680568837508947969221) (1287564213350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt5 : (1 : Int) * 1287564213350000000000 < (24680568837508947969221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23393004624158947969220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G012082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24680568837508947969221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24680568837508947969221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1287564213350000000000 * (24680568837508947969221 : Int) = (1287564213350000000000 : Int) * 1 * (24680568837508947969221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G012082F02AtanMagnitude) = N3.frac (1287564213350000000000) (24680568837508947969221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G012082F02AtanReduced = N3.frac (1287564213350000000000) (24680568837508947969221) := rfl
  have hInt14 : (24680568837508947969221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24680568837508947969221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1287564213350000000000 : Int) * 24680568837508947969221 = (1287564213350000000000 : Int) * 24680568837508947969221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G012082F02AtanMagnitude) = q11EdgeS003G012082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G012082F02AtanIndex_exact : atIdx q11EdgeS003G012082F02AtanReduced = q11EdgeS003G012082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G012082F02AtanReduced = N3.frac (1287564213350000000000) (24680568837508947969221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24680568837508947969221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24680568837508947969220 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1287564213350000000000 : Int) * 8 < (1 : Int) * 24680568837508947969221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14380055130708947969220 rfl
  have hBridge13 : q11EdgeS003G012082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G012082F02AtanIndex]
theorem q11EdgeS003G012082F02AtanRatio_exact : (q11EdgeS003G012082F02AtanReduced - (q11EdgeS003G012082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G012082F02AtanReduced * ((q11EdgeS003G012082F02AtanIndex : Rat) / 4)) = q11EdgeS003G012082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G012082F02AtanReduced = N3.frac (1287564213350000000000) (24680568837508947969221) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G012082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G012082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G012082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G012082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24680568837508947969221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24680568837508947969221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1287564213350000000000 : Int) * 1 - (0 : Int) * 24680568837508947969221) * (24680568837508947969221 : Int) = (1287564213350000000000 : Int) * 24680568837508947969221 * 1 := rfl
  have hBridge16 : (q11EdgeS003G012082F02AtanReduced - ((q11EdgeS003G012082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1287564213350000000000) (24680568837508947969221) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24680568837508947969221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1287564213350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24680568837508947969221 * 1 := rfl
  have hBridge22 : (q11EdgeS003G012082F02AtanReduced * ((q11EdgeS003G012082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G012082F02AtanReduced * ((q11EdgeS003G012082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24680568837508947969221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24680568837508947969221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1287564213350000000000 : Int) * 1 * (24680568837508947969221 : Int) = (1287564213350000000000 : Int) * 24680568837508947969221 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G012082F02AtanReduced - ((q11EdgeS003G012082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082F02AtanReduced * ((q11EdgeS003G012082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1287564213350000000000) (24680568837508947969221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G012082F02AtanRatio = N3.frac (1287564213350000000000) (24680568837508947969221) := rfl
  have hInt35 : (24680568837508947969221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24680568837508947969221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1287564213350000000000 : Int) * 24680568837508947969221 = (1287564213350000000000 : Int) * 24680568837508947969221 := rfl
  have hBridge38 : ((q11EdgeS003G012082F02AtanReduced - ((q11EdgeS003G012082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082F02AtanReduced * ((q11EdgeS003G012082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G012082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G012082F02AtanDown_exact : rdn q11EdgeS003G012082F02AtanRatio = q11EdgeS003G012082F02AtanDown := by
  have hBridge1 : q11EdgeS003G012082F02AtanRatio = N3.frac (1287564213350000000000) (24680568837508947969221) := rfl
  have hInt2 : 0 < (24680568837508947969221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (57360583275 : Int) * 24680568837508947969221 ≤ (1287564213350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281496463456692621225 rfl
  have hInt4 : (1287564213350000000000 : Int) * 1099511627776 < ((57360583275 : Int)+1) * 24680568837508947969221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16399072374052255347995 rfl
  have hBridge5 : (rdn q11EdgeS003G012082F02AtanRatio) = N3.frac (57360583275) 1099511627776 := root129_rdn_cert (57360583275 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082F02AtanDown = N3.frac (57360583275) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57360583275 : Int) * 1099511627776 = (57360583275 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G012082F02AtanRatio) = q11EdgeS003G012082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G012082F02AtanUp_exact : rup q11EdgeS003G012082F02AtanRatio = q11EdgeS003G012082F02AtanUp := by
  have hBridge1 : q11EdgeS003G012082F02AtanRatio = N3.frac (1287564213350000000000) (24680568837508947969221) := rfl
  have hInt2 : 0 < (24680568837508947969221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((57360583276 : Int)-1) * 24680568837508947969221 < (1287564213350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8281496463456692621224 rfl
  have hInt4 : (1287564213350000000000 : Int) * 1099511627776 ≤ (57360583276 : Int) * 24680568837508947969221 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16399072374052255347996 rfl
  have hBridge5 : (rup q11EdgeS003G012082F02AtanRatio) = N3.frac (57360583276) 1099511627776 := root129_rup_cert (57360583276 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082F02AtanUp = N3.frac (14340145819) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57360583276 : Int) * 274877906944 = (14340145819 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G012082F02AtanRatio) = q11EdgeS003G012082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G012082F02AtanH0 : Rat := ((198653151769554826375174547017418402759362116323697817951023118949841642795142268956572821809446219905436952585192692490577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS003G012082F02AtanH1 : Rat := ((164202946253355598286737335936777066418649721515370063442759509404332695757080666081191628658367477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS003G012082F02AtanH2 : Rat := ((135783304858966138405323273255482116036313510812550274525165615565955875877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G012082F02AtanH3 : Rat := ((16042562768645577093059653387950823420391798577111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G012082F02AtanH4 : Rat := ((13268571887138087034237311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G012082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082F02AtanP1 : Rat := ((3290236513648209725625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G012082F02AtanP2 : Rat := ((10825656315743925784086349339644837781640625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G012082F02AtanP3 : Rat := ((35618969694267017082901979442435859217874985652525528193603515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G012082F02AtanP4 : Rat := ((117194834666606348950324854040272925632330638848570495072579604373224952368316650390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G012082F02AtanP5 : Rat := ((385598724231033222737886197777674632792891367052431993779600845942346457656660463932160317783451080322265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G012082F02AtanP6 : Rat := ((1268711002081112200403403080788029256602979301191599671870519685562042978948458967959427992320044819829537799201071262359619140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G012082F02AtanH6_exact : hsum (-q11EdgeS003G012082F02AtanDown ^ 2) 6 0 = q11EdgeS003G012082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G012082F02AtanDown = N3.frac (57360583275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57360583275 : Int) * (57360583275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3290236513648209725625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F02AtanDown ^ 2) = (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) := pow_two q11EdgeS003G012082F02AtanDown
  have hBridge8 : (q11EdgeS003G012082F02AtanDown ^ 2) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F02AtanDown ^ 2)) = N3.frac (-3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G012082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G012082F02AtanH5_exact : hsum (-q11EdgeS003G012082F02AtanDown ^ 2) 5 1 = q11EdgeS003G012082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G012082F02AtanDown = N3.frac (57360583275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57360583275 : Int) * (57360583275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3290236513648209725625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F02AtanDown ^ 2) = (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) := pow_two q11EdgeS003G012082F02AtanDown
  have hBridge8 : (q11EdgeS003G012082F02AtanDown ^ 2) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F02AtanDown ^ 2)) = N3.frac (-3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3290236513648209725625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F02AtanDown ^ 2)) * q11EdgeS003G012082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082F02AtanDown ^ 2)) * q11EdgeS003G012082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082F02AtanDown ^ 2)) * q11EdgeS003G012082F02AtanH6)) = q11EdgeS003G012082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F02AtanDown ^ 2) 5 0 q11EdgeS003G012082F02AtanH6 q11EdgeS003G012082F02AtanH5 q11EdgeS003G012082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3753adf9c8c458da : q11EdgeS003G012082F02AtanH4 = N3.frac (13268571887138087034237311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G012082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F02AtanH4_exact : hsum (-q11EdgeS003G012082F02AtanDown ^ 2) 4 2 = q11EdgeS003G012082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G012082F02AtanDown = N3.frac (57360583275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57360583275 : Int) * (57360583275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3290236513648209725625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F02AtanDown ^ 2) = (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) := pow_two q11EdgeS003G012082F02AtanDown
  have hBridge8 : (q11EdgeS003G012082F02AtanDown ^ 2) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F02AtanDown ^ 2)) = N3.frac (-3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F02AtanH4 = N3.frac (13268571887138087034237311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3753adf9c8c458da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3290236513648209725625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3290236513648209725625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F02AtanDown ^ 2)) * q11EdgeS003G012082F02AtanH5) = N3.frac (-3290236513648209725625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3290236513648209725625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13268571887138087034237311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082F02AtanDown ^ 2)) * q11EdgeS003G012082F02AtanH5)) = N3.frac (13268571887138087034237311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13268571887138087034237311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13268571887138087034237311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082F02AtanDown ^ 2)) * q11EdgeS003G012082F02AtanH5)) = q11EdgeS003G012082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F02AtanDown ^ 2) 4 1 q11EdgeS003G012082F02AtanH5 q11EdgeS003G012082F02AtanH4 q11EdgeS003G012082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f8e745f10e9950e8 : q11EdgeS003G012082F02AtanH3 = N3.frac (16042562768645577093059653387950823420391798577111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G012082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F02AtanH3_exact : hsum (-q11EdgeS003G012082F02AtanDown ^ 2) 3 3 = q11EdgeS003G012082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G012082F02AtanDown = N3.frac (57360583275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57360583275 : Int) * (57360583275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3290236513648209725625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F02AtanDown ^ 2) = (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) := pow_two q11EdgeS003G012082F02AtanDown
  have hBridge8 : (q11EdgeS003G012082F02AtanDown ^ 2) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F02AtanDown ^ 2)) = N3.frac (-3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F02AtanH3 = N3.frac (16042562768645577093059653387950823420391798577111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f8e745f10e9950e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F02AtanH4 = N3.frac (13268571887138087034237311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3753adf9c8c458da
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3290236513648209725625 : Int) * (13268571887138087034237311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4850748856336429597268538846898542260494199375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F02AtanDown ^ 2)) * q11EdgeS003G012082F02AtanH4) = N3.frac (-4850748856336429597268538846898542260494199375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4850748856336429597268538846898542260494199375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16042562768645577093059653387950823420391798577111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082F02AtanDown ^ 2)) * q11EdgeS003G012082F02AtanH4)) = N3.frac (16042562768645577093059653387950823420391798577111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16042562768645577093059653387950823420391798577111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16042562768645577093059653387950823420391798577111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082F02AtanDown ^ 2)) * q11EdgeS003G012082F02AtanH4)) = q11EdgeS003G012082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F02AtanDown ^ 2) 3 2 q11EdgeS003G012082F02AtanH4 q11EdgeS003G012082F02AtanH3 q11EdgeS003G012082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_05701bd40a01b254 : q11EdgeS003G012082F02AtanH2 = N3.frac (135783304858966138405323273255482116036313510812550274525165615565955875877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G012082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F02AtanH2_exact : hsum (-q11EdgeS003G012082F02AtanDown ^ 2) 2 4 = q11EdgeS003G012082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G012082F02AtanDown = N3.frac (57360583275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57360583275 : Int) * (57360583275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3290236513648209725625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F02AtanDown ^ 2) = (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) := pow_two q11EdgeS003G012082F02AtanDown
  have hBridge8 : (q11EdgeS003G012082F02AtanDown ^ 2) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F02AtanDown ^ 2)) = N3.frac (-3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F02AtanH2 = N3.frac (135783304858966138405323273255482116036313510812550274525165615565955875877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_05701bd40a01b254
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F02AtanH3 = N3.frac (16042562768645577093059653387950823420391798577111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f8e745f10e9950e8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3290236513648209725625 : Int) * (16042562768645577093059653387950823420391798577111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-52783825793890994518126860344521936480549849374477050039612386715169375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F02AtanDown ^ 2)) * q11EdgeS003G012082F02AtanH3) = N3.frac (-52783825793890994518126860344521936480549849374477050039612386715169375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-52783825793890994518126860344521936480549849374477050039612386715169375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135783304858966138405323273255482116036313510812550274525165615565955875877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082F02AtanDown ^ 2)) * q11EdgeS003G012082F02AtanH3)) = N3.frac (135783304858966138405323273255482116036313510812550274525165615565955875877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135783304858966138405323273255482116036313510812550274525165615565955875877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135783304858966138405323273255482116036313510812550274525165615565955875877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082F02AtanDown ^ 2)) * q11EdgeS003G012082F02AtanH3)) = q11EdgeS003G012082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F02AtanDown ^ 2) 2 3 q11EdgeS003G012082F02AtanH3 q11EdgeS003G012082F02AtanH2 q11EdgeS003G012082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fb90a9a947f19ade : q11EdgeS003G012082F02AtanH1 = N3.frac (164202946253355598286737335936777066418649721515370063442759509404332695757080666081191628658367477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G012082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F02AtanH1_exact : hsum (-q11EdgeS003G012082F02AtanDown ^ 2) 1 5 = q11EdgeS003G012082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G012082F02AtanDown = N3.frac (57360583275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57360583275 : Int) * (57360583275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3290236513648209725625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F02AtanDown ^ 2) = (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) := pow_two q11EdgeS003G012082F02AtanDown
  have hBridge8 : (q11EdgeS003G012082F02AtanDown ^ 2) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F02AtanDown ^ 2)) = N3.frac (-3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F02AtanH1 = N3.frac (164202946253355598286737335936777066418649721515370063442759509404332695757080666081191628658367477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb90a9a947f19ade
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F02AtanH2 = N3.frac (135783304858966138405323273255482116036313510812550274525165615565955875877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_05701bd40a01b254
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3290236513648209725625 : Int) * (135783304858966138405323273255482116036313510812550274525165615565955875877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-89351837518159352559778479426148801919508902030733281054231465992741042676218756858817345249625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F02AtanDown ^ 2)) * q11EdgeS003G012082F02AtanH2) = N3.frac (-89351837518159352559778479426148801919508902030733281054231465992741042676218756858817345249625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-89351837518159352559778479426148801919508902030733281054231465992741042676218756858817345249625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164202946253355598286737335936777066418649721515370063442759509404332695757080666081191628658367477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082F02AtanDown ^ 2)) * q11EdgeS003G012082F02AtanH2)) = N3.frac (164202946253355598286737335936777066418649721515370063442759509404332695757080666081191628658367477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164202946253355598286737335936777066418649721515370063442759509404332695757080666081191628658367477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164202946253355598286737335936777066418649721515370063442759509404332695757080666081191628658367477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082F02AtanDown ^ 2)) * q11EdgeS003G012082F02AtanH2)) = q11EdgeS003G012082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F02AtanDown ^ 2) 1 4 q11EdgeS003G012082F02AtanH2 q11EdgeS003G012082F02AtanH1 q11EdgeS003G012082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0efbe714501c43af : q11EdgeS003G012082F02AtanH0 = N3.frac (198653151769554826375174547017418402759362116323697817951023118949841642795142268956572821809446219905436952585192692490577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G012082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F02AtanH0_exact : hsum (-q11EdgeS003G012082F02AtanDown ^ 2) 0 6 = q11EdgeS003G012082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G012082F02AtanDown = N3.frac (57360583275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57360583275 : Int) * (57360583275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3290236513648209725625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F02AtanDown ^ 2) = (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) := pow_two q11EdgeS003G012082F02AtanDown
  have hBridge8 : (q11EdgeS003G012082F02AtanDown ^ 2) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F02AtanDown ^ 2)) = N3.frac (-3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F02AtanH0 = N3.frac (198653151769554826375174547017418402759362116323697817951023118949841642795142268956572821809446219905436952585192692490577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0efbe714501c43af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F02AtanH1 = N3.frac (164202946253355598286737335936777066418649721515370063442759509404332695757080666081191628658367477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb90a9a947f19ade
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3290236513648209725625 : Int) * (164202946253355598286737335936777066418649721515370063442759509404332695757080666081191628658367477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-180088843137135028331229226813511564025229724152392536937651503788224100154503029909870393124393115127591656708864499375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F02AtanDown ^ 2)) * q11EdgeS003G012082F02AtanH1) = N3.frac (-180088843137135028331229226813511564025229724152392536937651503788224100154503029909870393124393115127591656708864499375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-180088843137135028331229226813511564025229724152392536937651503788224100154503029909870393124393115127591656708864499375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198653151769554826375174547017418402759362116323697817951023118949841642795142268956572821809446219905436952585192692490577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082F02AtanDown ^ 2)) * q11EdgeS003G012082F02AtanH1)) = N3.frac (198653151769554826375174547017418402759362116323697817951023118949841642795142268956572821809446219905436952585192692490577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198653151769554826375174547017418402759362116323697817951023118949841642795142268956572821809446219905436952585192692490577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198653151769554826375174547017418402759362116323697817951023118949841642795142268956572821809446219905436952585192692490577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082F02AtanDown ^ 2)) * q11EdgeS003G012082F02AtanH1)) = q11EdgeS003G012082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F02AtanDown ^ 2) 0 5 q11EdgeS003G012082F02AtanH1 q11EdgeS003G012082F02AtanH0 q11EdgeS003G012082F02AtanH1_exact hBridge33
theorem q11EdgeS003G012082F02AtanP0_exact : (q11EdgeS003G012082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G012082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G012082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a748a6e248181213 : q11EdgeS003G012082F02AtanP1 = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G012082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F02AtanP1_exact : (q11EdgeS003G012082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G012082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G012082F02AtanP1 = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a748a6e248181213
  have hBridge2 : q11EdgeS003G012082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082F02AtanDown = N3.frac (57360583275) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57360583275 : Int) * (57360583275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3290236513648209725625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F02AtanDown ^ 2) = (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) := pow_two q11EdgeS003G012082F02AtanDown
  have hBridge10 : (q11EdgeS003G012082F02AtanDown ^ 2) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3290236513648209725625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3290236513648209725625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F02AtanP0 * (q11EdgeS003G012082F02AtanDown ^ 2)) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3290236513648209725625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3290236513648209725625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F02AtanP0 * (q11EdgeS003G012082F02AtanDown ^ 2)) = q11EdgeS003G012082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F02AtanDown ^ 2) 0 q11EdgeS003G012082F02AtanP0 q11EdgeS003G012082F02AtanP1 q11EdgeS003G012082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3fd485f64af9abbb : q11EdgeS003G012082F02AtanP2 = N3.frac (10825656315743925784086349339644837781640625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G012082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F02AtanP2_exact : (q11EdgeS003G012082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G012082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G012082F02AtanP2 = N3.frac (10825656315743925784086349339644837781640625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3fd485f64af9abbb
  have hBridge2 : q11EdgeS003G012082F02AtanP1 = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a748a6e248181213
  have hBridge3 : q11EdgeS003G012082F02AtanDown = N3.frac (57360583275) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57360583275 : Int) * (57360583275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3290236513648209725625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F02AtanDown ^ 2) = (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) := pow_two q11EdgeS003G012082F02AtanDown
  have hBridge10 : (q11EdgeS003G012082F02AtanDown ^ 2) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3290236513648209725625 : Int) * (3290236513648209725625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (10825656315743925784086349339644837781640625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F02AtanP1 * (q11EdgeS003G012082F02AtanDown ^ 2)) = N3.frac (10825656315743925784086349339644837781640625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10825656315743925784086349339644837781640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (10825656315743925784086349339644837781640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F02AtanP1 * (q11EdgeS003G012082F02AtanDown ^ 2)) = q11EdgeS003G012082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F02AtanDown ^ 2) 1 q11EdgeS003G012082F02AtanP1 q11EdgeS003G012082F02AtanP2 q11EdgeS003G012082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a2688ab0c560a0c3 : q11EdgeS003G012082F02AtanP3 = N3.frac (35618969694267017082901979442435859217874985652525528193603515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G012082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F02AtanP3_exact : (q11EdgeS003G012082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G012082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G012082F02AtanP3 = N3.frac (35618969694267017082901979442435859217874985652525528193603515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2688ab0c560a0c3
  have hBridge2 : q11EdgeS003G012082F02AtanP2 = N3.frac (10825656315743925784086349339644837781640625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3fd485f64af9abbb
  have hBridge3 : q11EdgeS003G012082F02AtanDown = N3.frac (57360583275) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57360583275 : Int) * (57360583275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3290236513648209725625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F02AtanDown ^ 2) = (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) := pow_two q11EdgeS003G012082F02AtanDown
  have hBridge10 : (q11EdgeS003G012082F02AtanDown ^ 2) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10825656315743925784086349339644837781640625 : Int) * (3290236513648209725625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (35618969694267017082901979442435859217874985652525528193603515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F02AtanP2 * (q11EdgeS003G012082F02AtanDown ^ 2)) = N3.frac (35618969694267017082901979442435859217874985652525528193603515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35618969694267017082901979442435859217874985652525528193603515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (35618969694267017082901979442435859217874985652525528193603515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F02AtanP2 * (q11EdgeS003G012082F02AtanDown ^ 2)) = q11EdgeS003G012082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F02AtanDown ^ 2) 2 q11EdgeS003G012082F02AtanP2 q11EdgeS003G012082F02AtanP3 q11EdgeS003G012082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6527fbceff02eb82 : q11EdgeS003G012082F02AtanP4 = N3.frac (117194834666606348950324854040272925632330638848570495072579604373224952368316650390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G012082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F02AtanP4_exact : (q11EdgeS003G012082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G012082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G012082F02AtanP4 = N3.frac (117194834666606348950324854040272925632330638848570495072579604373224952368316650390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6527fbceff02eb82
  have hBridge2 : q11EdgeS003G012082F02AtanP3 = N3.frac (35618969694267017082901979442435859217874985652525528193603515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2688ab0c560a0c3
  have hBridge3 : q11EdgeS003G012082F02AtanDown = N3.frac (57360583275) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57360583275 : Int) * (57360583275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3290236513648209725625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F02AtanDown ^ 2) = (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) := pow_two q11EdgeS003G012082F02AtanDown
  have hBridge10 : (q11EdgeS003G012082F02AtanDown ^ 2) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35618969694267017082901979442435859217874985652525528193603515625 : Int) * (3290236513648209725625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (117194834666606348950324854040272925632330638848570495072579604373224952368316650390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F02AtanP3 * (q11EdgeS003G012082F02AtanDown ^ 2)) = N3.frac (117194834666606348950324854040272925632330638848570495072579604373224952368316650390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117194834666606348950324854040272925632330638848570495072579604373224952368316650390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (117194834666606348950324854040272925632330638848570495072579604373224952368316650390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F02AtanP3 * (q11EdgeS003G012082F02AtanDown ^ 2)) = q11EdgeS003G012082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F02AtanDown ^ 2) 3 q11EdgeS003G012082F02AtanP3 q11EdgeS003G012082F02AtanP4 q11EdgeS003G012082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a97fb59653fe3652 : q11EdgeS003G012082F02AtanP5 = N3.frac (385598724231033222737886197777674632792891367052431993779600845942346457656660463932160317783451080322265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G012082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F02AtanP5_exact : (q11EdgeS003G012082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G012082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G012082F02AtanP5 = N3.frac (385598724231033222737886197777674632792891367052431993779600845942346457656660463932160317783451080322265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a97fb59653fe3652
  have hBridge2 : q11EdgeS003G012082F02AtanP4 = N3.frac (117194834666606348950324854040272925632330638848570495072579604373224952368316650390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6527fbceff02eb82
  have hBridge3 : q11EdgeS003G012082F02AtanDown = N3.frac (57360583275) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57360583275 : Int) * (57360583275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3290236513648209725625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F02AtanDown ^ 2) = (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) := pow_two q11EdgeS003G012082F02AtanDown
  have hBridge10 : (q11EdgeS003G012082F02AtanDown ^ 2) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (117194834666606348950324854040272925632330638848570495072579604373224952368316650390625 : Int) * (3290236513648209725625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (385598724231033222737886197777674632792891367052431993779600845942346457656660463932160317783451080322265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F02AtanP4 * (q11EdgeS003G012082F02AtanDown ^ 2)) = N3.frac (385598724231033222737886197777674632792891367052431993779600845942346457656660463932160317783451080322265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (385598724231033222737886197777674632792891367052431993779600845942346457656660463932160317783451080322265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (385598724231033222737886197777674632792891367052431993779600845942346457656660463932160317783451080322265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F02AtanP4 * (q11EdgeS003G012082F02AtanDown ^ 2)) = q11EdgeS003G012082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F02AtanDown ^ 2) 4 q11EdgeS003G012082F02AtanP4 q11EdgeS003G012082F02AtanP5 q11EdgeS003G012082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c4be169a5cf1c7cb : q11EdgeS003G012082F02AtanP6 = N3.frac (1268711002081112200403403080788029256602979301191599671870519685562042978948458967959427992320044819829537799201071262359619140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G012082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F02AtanP6_exact : (q11EdgeS003G012082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G012082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G012082F02AtanP6 = N3.frac (1268711002081112200403403080788029256602979301191599671870519685562042978948458967959427992320044819829537799201071262359619140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c4be169a5cf1c7cb
  have hBridge2 : q11EdgeS003G012082F02AtanP5 = N3.frac (385598724231033222737886197777674632792891367052431993779600845942346457656660463932160317783451080322265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a97fb59653fe3652
  have hBridge3 : q11EdgeS003G012082F02AtanDown = N3.frac (57360583275) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57360583275 : Int) * (57360583275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3290236513648209725625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F02AtanDown ^ 2) = (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanDown) := pow_two q11EdgeS003G012082F02AtanDown
  have hBridge10 : (q11EdgeS003G012082F02AtanDown ^ 2) = N3.frac (3290236513648209725625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (385598724231033222737886197777674632792891367052431993779600845942346457656660463932160317783451080322265625 : Int) * (3290236513648209725625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1268711002081112200403403080788029256602979301191599671870519685562042978948458967959427992320044819829537799201071262359619140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F02AtanP5 * (q11EdgeS003G012082F02AtanDown ^ 2)) = N3.frac (1268711002081112200403403080788029256602979301191599671870519685562042978948458967959427992320044819829537799201071262359619140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1268711002081112200403403080788029256602979301191599671870519685562042978948458967959427992320044819829537799201071262359619140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1268711002081112200403403080788029256602979301191599671870519685562042978948458967959427992320044819829537799201071262359619140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F02AtanP5 * (q11EdgeS003G012082F02AtanDown ^ 2)) = q11EdgeS003G012082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F02AtanDown ^ 2) 5 q11EdgeS003G012082F02AtanP5 q11EdgeS003G012082F02AtanP6 q11EdgeS003G012082F02AtanP5_exact hBridge19
def q11EdgeS003G012082F02AtanSeries : QI := ⟨((179082036336348022579272280590434007553905502008994153090444051134223116987905644611198510853482346871086423509661591681218973035635326402955188180282221197025 : Rat) / (1001 * 2 ^ 520)), ((179082036339472904085335064178526526463043676856777438494028511397950328258400035667847843096954268222081209898151244732215933383478268350009389571928016881951 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS003G012082F02AtanShifted : QI := ⟨((179082036336348022579272280590434007553905502008994153090444051134223116987905644611198510853482346871086423509661591681218973035635326402955188180282221197025 : Rat) / (1001 * 2 ^ 520)), ((179082036339472904085335064178526526463043676856777438494028511397950328258400035667847843096954268222081209898151244732215933383478268350009389571928016881951 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS003G012082F02AtanPositive : QI := ⟨((497618583440453549712696663816859323359373736836030437663197219418044402395960014334369369004123748619781667814378615591882680460702087277275869406224824432826981930055718673 : Rat) / (95462799072265625 * 2 ^ 520)), ((497618583440751561637749491626438158820120538364721202274422464140633497803207942559243975523815650362853366183332791834217775329085506580625564532435522234995538763875920111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G012082F02AtanValue : QI := ⟨((208725024499 : Rat) / 137438953472), ((834900097997 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_20f9249dc718aa8f : q11EdgeS003G012082F02AtanSeries.lo = N3.frac (179082036336348022579272280590434007553905502008994153090444051134223116987905644611198510853482346871086423509661591681218973035635326402955188180282221197025) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3655143026218678 : q11EdgeS003G012082F02AtanSeries.hi = N3.frac (179082036339472904085335064178526526463043676856777438494028511397950328258400035667847843096954268222081209898151244732215933383478268350009389571928016881951) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F02AtanSeries_exact : atser q11EdgeS003G012082F02AtanRatio = q11EdgeS003G012082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G012082F02AtanRatio q11EdgeS003G012082F02AtanDown q11EdgeS003G012082F02AtanUp q11EdgeS003G012082F02AtanH0 q11EdgeS003G012082F02AtanP6 q11EdgeS003G012082F02AtanSeries
    q11EdgeS003G012082F02AtanDown_exact q11EdgeS003G012082F02AtanUp_exact q11EdgeS003G012082F02AtanH0_exact q11EdgeS003G012082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F02AtanDown = N3.frac (57360583275) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G012082F02AtanUp = N3.frac (14340145819) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G012082F02AtanH0 = N3.frac (198653151769554826375174547017418402759362116323697817951023118949841642795142268956572821809446219905436952585192692490577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0efbe714501c43af
  have hBridge7 : q11EdgeS003G012082F02AtanP6 = N3.frac (1268711002081112200403403080788029256602979301191599671870519685562042978948458967959427992320044819829537799201071262359619140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c4be169a5cf1c7cb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (57360583275 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57360583275 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G012082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (57360583275 : Int) * (198653151769554826375174547017418402759362116323697817951023118949841642795142268956572821809446219905436952585192692490577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (11394860654918763227971365996853031166995880459265705542515451485972622099613561883955942704002476078519778944025171969527209161299675 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanH0) = N3.frac (11394860654918763227971365996853031166995880459265705542515451485972622099613561883955942704002476078519778944025171969527209161299675) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (57360583275 : Int) * (1268711002081112200403403080788029256602979301191599671870519685562042978948458967959427992320044819829537799201071262359619140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (72774003086782334675857891008933304796511537819102059708791619441208381473102152564557326174839991339564574235833276613788306713104248046875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanP6) = N3.frac (72774003086782334675857891008933304796511537819102059708791619441208381473102152564557326174839991339564574235833276613788306713104248046875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (72774003086782334675857891008933304796511537819102059708791619441208381473102152564557326174839991339564574235833276613788306713104248046875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (72774003086782334675857891008933304796511537819102059708791619441208381473102152564557326174839991339564574235833276613788306713104248046875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanP6) / (13 : Rat)) = N3.frac (72774003086782334675857891008933304796511537819102059708791619441208381473102152564557326174839991339564574235833276613788306713104248046875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((11394860654918763227971365996853031166995880459265705542515451485972622099613561883955942704002476078519778944025171969527209161299675 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (72774003086782334675857891008933304796511537819102059708791619441208381473102152564557326174839991339564574235833276613788306713104248046875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (179082036336348022579272280590434007553905502008994153090444051134223116987905644611198510853482346871086423509661591681218973035635326402955188180282221197025 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanH0) - ((q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanP6) / (13 : Rat))) = N3.frac (179082036336348022579272280590434007553905502008994153090444051134223116987905644611198510853482346871086423509661591681218973035635326402955188180282221197025) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((11394860654918763227971365996853031166995880459265705542515451485972622099613561883955942704002476078519778944025171969527209161299675 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (72774003086782334675857891008933304796511537819102059708791619441208381473102152564557326174839991339564574235833276613788306713104248046875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (179082036336348033786468755954913547636020717384723091753220875275940312141815038557289257711213841812914654435020257974163405353959924926354421998336420415775 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanH0) + ((q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanP6) / (13 : Rat))) = N3.frac (179082036336348033786468755954913547636020717384723091753220875275940312141815038557289257711213841812914654435020257974163405353959924926354421998336420415775) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14340145819 : Int) * 1099511627776 - (57360583275 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G012082F02AtanUp - q11EdgeS003G012082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((179082036336348033786468755954913547636020717384723091753220875275940312141815038557289257711213841812914654435020257974163405353959924926354421998336420415775 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (179082036339472904085335064178526526463043676856777438494028511397950328258400035667847843096954268222081209898151244732215933383478268350009389571928016881951 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanH0) + ((q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G012082F02AtanUp - q11EdgeS003G012082F02AtanDown)) = N3.frac (179082036339472904085335064178526526463043676856777438494028511397950328258400035667847843096954268222081209898151244732215933383478268350009389571928016881951) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G012082F02AtanSeries.lo = N3.frac (179082036336348022579272280590434007553905502008994153090444051134223116987905644611198510853482346871086423509661591681218973035635326402955188180282221197025) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20f9249dc718aa8f
  have hBridge52 : q11EdgeS003G012082F02AtanSeries.hi = N3.frac (179082036339472904085335064178526526463043676856777438494028511397950328258400035667847843096954268222081209898151244732215933383478268350009389571928016881951) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3655143026218678
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (179082036336348022579272280590434007553905502008994153090444051134223116987905644611198510853482346871086423509661591681218973035635326402955188180282221197025 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (179082036336348022579272280590434007553905502008994153090444051134223116987905644611198510853482346871086423509661591681218973035635326402955188180282221197025 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanH0) - ((q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanP6) / (13 : Rat))) = q11EdgeS003G012082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (179082036339472904085335064178526526463043676856777438494028511397950328258400035667847843096954268222081209898151244732215933383478268350009389571928016881951 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (179082036339472904085335064178526526463043676856777438494028511397950328258400035667847843096954268222081209898151244732215933383478268350009389571928016881951 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanH0) + ((q11EdgeS003G012082F02AtanDown * q11EdgeS003G012082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G012082F02AtanUp - q11EdgeS003G012082F02AtanDown)) = q11EdgeS003G012082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_57db5bbf18d3a1ad : q11EdgeS003G012082F02AtanShifted.lo = N3.frac (179082036336348022579272280590434007553905502008994153090444051134223116987905644611198510853482346871086423509661591681218973035635326402955188180282221197025) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0fd423b5802e57bf : q11EdgeS003G012082F02AtanShifted.hi = N3.frac (179082036339472904085335064178526526463043676856777438494028511397950328258400035667847843096954268222081209898151244732215933383478268350009389571928016881951) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F02AtanShifted_exact : atanS q11EdgeS003G012082F02AtanReduced = q11EdgeS003G012082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G012082F02AtanReduced q11EdgeS003G012082F02AtanRatio q11EdgeS003G012082F02AtanIndex q11EdgeS003G012082F02AtanSeries q11EdgeS003G012082F02AtanShifted
    q11EdgeS003G012082F02AtanIndex_exact q11EdgeS003G012082F02AtanRatio_exact q11EdgeS003G012082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F02AtanSeries.lo = N3.frac (179082036336348022579272280590434007553905502008994153090444051134223116987905644611198510853482346871086423509661591681218973035635326402955188180282221197025) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20f9249dc718aa8f
  have hBridge5 : q11EdgeS003G012082F02AtanSeries.hi = N3.frac (179082036339472904085335064178526526463043676856777438494028511397950328258400035667847843096954268222081209898151244732215933383478268350009389571928016881951) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3655143026218678
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (179082036336348022579272280590434007553905502008994153090444051134223116987905644611198510853482346871086423509661591681218973035635326402955188180282221197025 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (179082036336348022579272280590434007553905502008994153090444051134223116987905644611198510853482346871086423509661591681218973035635326402955188180282221197025 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G012082F02AtanSeries.lo) = N3.frac (179082036336348022579272280590434007553905502008994153090444051134223116987905644611198510853482346871086423509661591681218973035635326402955188180282221197025) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (179082036339472904085335064178526526463043676856777438494028511397950328258400035667847843096954268222081209898151244732215933383478268350009389571928016881951 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (179082036339472904085335064178526526463043676856777438494028511397950328258400035667847843096954268222081209898151244732215933383478268350009389571928016881951 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G012082F02AtanSeries.hi) = N3.frac (179082036339472904085335064178526526463043676856777438494028511397950328258400035667847843096954268222081209898151244732215933383478268350009389571928016881951) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G012082F02AtanShifted.lo = N3.frac (179082036336348022579272280590434007553905502008994153090444051134223116987905644611198510853482346871086423509661591681218973035635326402955188180282221197025) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57db5bbf18d3a1ad
  have hBridge17 : q11EdgeS003G012082F02AtanShifted.hi = N3.frac (179082036339472904085335064178526526463043676856777438494028511397950328258400035667847843096954268222081209898151244732215933383478268350009389571928016881951) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fd423b5802e57bf
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (179082036336348022579272280590434007553905502008994153090444051134223116987905644611198510853482346871086423509661591681218973035635326402955188180282221197025 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (179082036336348022579272280590434007553905502008994153090444051134223116987905644611198510853482346871086423509661591681218973035635326402955188180282221197025 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G012082F02AtanSeries.lo) = q11EdgeS003G012082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (179082036339472904085335064178526526463043676856777438494028511397950328258400035667847843096954268222081209898151244732215933383478268350009389571928016881951 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (179082036339472904085335064178526526463043676856777438494028511397950328258400035667847843096954268222081209898151244732215933383478268350009389571928016881951 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G012082F02AtanSeries.hi) = q11EdgeS003G012082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G012082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_05e1d2c9a4f361be : q11EdgeS003G012082F02AtanPositive.lo = N3.frac (497618583440453549712696663816859323359373736836030437663197219418044402395960014334369369004123748619781667814378615591882680460702087277275869406224824432826981930055718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_131b1736659bab7d : q11EdgeS003G012082F02AtanPositive.hi = N3.frac (497618583440751561637749491626438158820120538364721202274422464140633497803207942559243975523815650362853366183332791834217775329085506580625564532435522234995538763875920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F02AtanPositive_exact : atanP q11EdgeS003G012082F02AtanMagnitude = q11EdgeS003G012082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G012082F02AtanMagnitude q11EdgeS003G012082F02AtanReduced q11EdgeS003G012082F02AtanShifted q11EdgeS003G012082F02AtanPositive
    q11EdgeS003G012082F02AtanReduced_exact q11EdgeS003G012082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F02AtanMagnitude = N3.frac (24680568837508947969221) (1287564213350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt7 : (1 : Int) * 1287564213350000000000 < (24680568837508947969221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23393004624158947969220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G012082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G012082F02AtanShifted.lo = N3.frac (179082036336348022579272280590434007553905502008994153090444051134223116987905644611198510853482346871086423509661591681218973035635326402955188180282221197025) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57db5bbf18d3a1ad
  have hBridge24 : q11EdgeS003G012082F02AtanShifted.hi = N3.frac (179082036339472904085335064178526526463043676856777438494028511397950328258400035667847843096954268222081209898151244732215933383478268350009389571928016881951) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fd423b5802e57bf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (179082036339472904085335064178526526463043676856777438494028511397950328258400035667847843096954268222081209898151244732215933383478268350009389571928016881951 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (497618583440453549712696663816859323359373736836030437663197219418044402395960014334369369004123748619781667814378615591882680460702087277275869406224824432826981930055718673 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082F02AtanShifted.hi) = N3.frac (497618583440453549712696663816859323359373736836030437663197219418044402395960014334369369004123748619781667814378615591882680460702087277275869406224824432826981930055718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (179082036336348022579272280590434007553905502008994153090444051134223116987905644611198510853482346871086423509661591681218973035635326402955188180282221197025 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (497618583440751561637749491626438158820120538364721202274422464140633497803207942559243975523815650362853366183332791834217775329085506580625564532435522234995538763875920111 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082F02AtanShifted.lo) = N3.frac (497618583440751561637749491626438158820120538364721202274422464140633497803207942559243975523815650362853366183332791834217775329085506580625564532435522234995538763875920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G012082F02AtanPositive.lo = N3.frac (497618583440453549712696663816859323359373736836030437663197219418044402395960014334369369004123748619781667814378615591882680460702087277275869406224824432826981930055718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05e1d2c9a4f361be
  have hBridge46 : q11EdgeS003G012082F02AtanPositive.hi = N3.frac (497618583440751561637749491626438158820120538364721202274422464140633497803207942559243975523815650362853366183332791834217775329085506580625564532435522234995538763875920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_131b1736659bab7d
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (497618583440453549712696663816859323359373736836030437663197219418044402395960014334369369004123748619781667814378615591882680460702087277275869406224824432826981930055718673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (497618583440453549712696663816859323359373736836030437663197219418044402395960014334369369004123748619781667814378615591882680460702087277275869406224824432826981930055718673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082F02AtanShifted.hi) = q11EdgeS003G012082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (497618583440751561637749491626438158820120538364721202274422464140633497803207942559243975523815650362853366183332791834217775329085506580625564532435522234995538763875920111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (497618583440751561637749491626438158820120538364721202274422464140633497803207942559243975523815650362853366183332791834217775329085506580625564532435522234995538763875920111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082F02AtanShifted.lo) = q11EdgeS003G012082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G012082F02AtanValue_exact : atanI q11EdgeS003G012082F02AtanArgument = q11EdgeS003G012082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G012082F02AtanArgument q11EdgeS003G012082F02AtanMagnitude q11EdgeS003G012082F02AtanPositive q11EdgeS003G012082F02AtanValue
    q11EdgeS003G012082F02AtanMagnitude_exact q11EdgeS003G012082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F02AtanArgument = N3.frac (24680568837508947969221) (1287564213350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt7 : (0 : Int) * 1287564213350000000000 ≤ (24680568837508947969221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24680568837508947969221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G012082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082F02AtanPositive.lo = N3.frac (497618583440453549712696663816859323359373736836030437663197219418044402395960014334369369004123748619781667814378615591882680460702087277275869406224824432826981930055718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05e1d2c9a4f361be
  have hBridge10 : q11EdgeS003G012082F02AtanPositive.hi = N3.frac (497618583440751561637749491626438158820120538364721202274422464140633497803207942559243975523815650362853366183332791834217775329085506580625564532435522234995538763875920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_131b1736659bab7d
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1669800195992 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (497618583440453549712696663816859323359373736836030437663197219418044402395960014334369369004123748619781667814378615591882680460702087277275869406224824432826981930055718673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3054107725425474680843265750148850873249418833102270548816788715692118415875995306666556884443729685981357191864022663941358450456165105702407049613572088901416527748661248 rfl
  have hInt13 : (497618583440453549712696663816859323359373736836030437663197219418044402395960014334369369004123748619781667814378615591882680460702087277275869406224824432826981930055718673 : Int) * 1099511627776 < ((1669800195992 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 324612292124978326507477022902293824263636449975808514878460677230730874604231927637148779357379276444822399889304740444081288929786962738935778562082965511098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS003G012082F02AtanPositive.lo) = N3.frac (1669800195992) 1099511627776 := root129_rdn_cert (1669800195992 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1669800195994 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (497618583440751561637749491626438158820120538364721202274422464140633497803207942559243975523815650362853366183332791834217775329085506580625564532435522234995538763875920111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3055284686515693194388919541892877132751313850516111839429171179804316331260860316796304172435527480868143073742461543556546984976254834322324645092581567319828135344603135 rfl
  have hInt17 : (497618583440751561637749491626438158820120538364721202274422464140633497803207942559243975523815650362853366183332791834217775329085506580625564532435522234995538763875920111 : Int) * 1099511627776 ≤ (1669800195994 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 324611115163888107993931369110549798004134554958394673587848294766618676688847062627019032069387478649935614007426301564466100395266873010315860966603956032680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS003G012082F02AtanPositive.hi) = N3.frac (1669800195994) 1099511627776 := root129_rup_cert (1669800195994 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G012082F02AtanValue.lo = N3.frac (208725024499) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G012082F02AtanValue.hi = N3.frac (834900097997) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1669800195992 : Int) * 137438953472 = (208725024499 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G012082F02AtanPositive.lo) = q11EdgeS003G012082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1669800195994 : Int) * 549755813888 = (834900097997 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G012082F02AtanPositive.hi) = q11EdgeS003G012082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G012082F02 : EV := ⟨⟨((3561947727631 : Rat) / 1099511627776), ((890486931949 : Rat) / 274877906944)⟩, ⟨((1743134230403 : Rat) / 1099511627776), ((3486268460873 : Rat) / 2199023255552)⟩, ⟨((208725024499 : Rat) / 137438953472), ((834900097997 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G012082F02AtU_exact : edge q11EdgeS003G012082F02U q11EdgeS003G012082Y = q11EdgeS003G012082F02 := by
  refine q11Edge082_exact q11EdgeS003G012082F02U q11EdgeS003G012082Y q11EdgeS003G012082F02LogArgument q11EdgeS003G012082F02AtanArgument q11EdgeS003G012082F02LogValue q11EdgeS003G012082F02AtanValue q11EdgeS003G012082F02
    q11EdgeS003G012082F02LogArgument_exact q11EdgeS003G012082F02AtanArgument_exact q11EdgeS003G012082F02LogValue_exact q11EdgeS003G012082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F02U = N3.frac (24680568837508947969221) (5063226162868732645000) := rfl
  have hBridge5 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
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
  have hInt17 : 0 < (5063226162868732645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5063226162868732644999 rfl
  have hInt18 : (0 : Int) * 5063226162868732645000 ≤ (24680568837508947969221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24680568837508947969221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G012082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1012645232573746529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1012645232573746528 rfl
  have hInt22 : (0 : Int) * 1012645232573746529 ≤ (257512842670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257512842670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G012082F02LogValue.lo = N3.frac (1743134230403) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G012082F02LogValue.hi = N3.frac (3486268460873) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1743134230403 : Int) * (1099511627776 : Int) = (1743134230403 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F02LogValue.lo) = N3.frac (1743134230403) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3486268460873 : Int) * (2199023255552 : Int) = (3486268460873 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F02LogValue.hi) = N3.frac (3486268460873) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G012082F02AtanValue.lo = N3.frac (208725024499) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G012082F02AtanValue.hi = N3.frac (834900097997) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1743134230403 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (643622602627 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F02LogValue.lo) - (1 : Rat)) = N3.frac (643622602627) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24680568837508947969221 : Int) * (643622602627 : Int) * (5567076040133830720318099947520000 : Int) = (15884971949512340951350746309743567 : Int) * 5063226162868732645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F02LogValue.lo) - (1 : Rat))) = N3.frac (15884971949512340951350746309743567) (5567076040133830720318099947520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1087319539088638812562128896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (257512842670000000 : Int) * (208725024499 : Int) * (1087319539088638812562128896 : Int) = (419916987461741270096328125 : Int) * 1012645232573746529 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G012082Y * q11EdgeS003G012082F02AtanValue.lo) = N3.frac (419916987461741270096328125) (1087319539088638812562128896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1087319539088638812562128896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15884971949512340951350746309743567 : Int) * 1087319539088638812562128896 + (419916987461741270096328125 : Int) * 5567076040133830720318099947520000) * (5567076040133830720318099947520000 : Int) = (18034946925316456254243946309743567 : Int) * 5567076040133830720318099947520000 * 1087319539088638812562128896 := rfl
  have hBridge57 : ((q11EdgeS003G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F02AtanValue.lo)) = N3.frac (18034946925316456254243946309743567) (5567076040133830720318099947520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3486268460873 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1287245205321 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F02LogValue.hi) - (1 : Rat)) = N3.frac (1287245205321) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11134152080267661440636199895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24680568837508947969221 : Int) * (1287245205321 : Int) * (11134152080267661440636199895040000 : Int) = (31769943900678280014814592133424941 : Int) * 5063226162868732645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F02LogValue.hi) - (1 : Rat))) = N3.frac (31769943900678280014814592133424941) (11134152080267661440636199895040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4349278156354555250248515584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (257512842670000000 : Int) * (834900097997 : Int) * (4349278156354555250248515584 : Int) = (1679667949848976899468671875 : Int) * 1012645232573746529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G012082Y * q11EdgeS003G012082F02AtanValue.hi) = N3.frac (1679667949848976899468671875) (4349278156354555250248515584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11134152080267661440636199895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4349278156354555250248515584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11134152080267661440636199895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31769943900678280014814592133424941 : Int) * 4349278156354555250248515584 + (1679667949848976899468671875 : Int) * 11134152080267661440636199895040000) * (11134152080267661440636199895040000 : Int) = (36069893852291660877454392133424941 : Int) * 11134152080267661440636199895040000 * 4349278156354555250248515584 := rfl
  have hBridge77 : ((q11EdgeS003G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F02AtanValue.hi)) = N3.frac (36069893852291660877454392133424941) (11134152080267661440636199895040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5567076040133830720318099947520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3561947727631 : Int) * 5567076040133830720318099947520000 ≤ (18034946925316456254243946309743567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4779028659381105671693287389396992 rfl
  have hInt80 : (18034946925316456254243946309743567 : Int) * 1099511627776 < ((3561947727631 : Int)+1) * 5567076040133830720318099947520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 788047380752725048624812558123007 rfl
  have hBridge81 : (rdn ((q11EdgeS003G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F02AtanValue.lo))) = N3.frac (3561947727631) 1099511627776 := root129_rdn_cert (3561947727631 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11134152080267661440636199895040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3561947727796 : Int)-1) * 11134152080267661440636199895040000 < (36069893852291660877454392133424941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7370235388006658461520766189961215 rfl
  have hInt84 : (36069893852291660877454392133424941 : Int) * 1099511627776 ≤ (3561947727796 : Int) * 11134152080267661440636199895040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3763916692261002979115433705078784 rfl
  have hBridge85 : (rup ((q11EdgeS003G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F02AtanValue.hi))) = N3.frac (3561947727796) 1099511627776 := root129_rup_cert (3561947727796 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G012082F02.g.lo = N3.frac (3561947727631) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3561947727631 : Int) * 1099511627776 = (3561947727631 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F02AtanValue.lo))) = q11EdgeS003G012082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G012082F02.g.hi = N3.frac (890486931949) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3561947727796 : Int) * 274877906944 = (890486931949 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F02AtanValue.hi))) = q11EdgeS003G012082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G012082F02.l.lo = N3.frac (1743134230403) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1743134230403 : Int) * 1099511627776 = (1743134230403 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F02LogValue.lo) = q11EdgeS003G012082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G012082F02.l.hi = N3.frac (3486268460873) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3486268460873 : Int) * 2199023255552 = (3486268460873 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F02LogValue.hi) = q11EdgeS003G012082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G012082F02.a.lo = N3.frac (208725024499) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (208725024499 : Int) * 137438953472 = (208725024499 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G012082F02AtanValue.lo = q11EdgeS003G012082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G012082F02.a.hi = N3.frac (834900097997) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (834900097997 : Int) * 549755813888 = (834900097997 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G012082F02AtanValue.hi = q11EdgeS003G012082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G012082F02_exact : edge (q11EdgeS003G012082X + frequencyEdge 2) q11EdgeS003G012082Y = q11EdgeS003G012082F02 := by
  rw [q11EdgeS003G012082F02U_exact]
  exact q11EdgeS003G012082F02AtU_exact

end Li2Lean.P0.Q11Data
end
