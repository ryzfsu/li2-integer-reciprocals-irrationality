/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G025.Coordinates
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
def q11EdgeS001G025082E2U : Rat := ((501205109170449921329 : Rat) / 1253160120374639605000)
def q11EdgeS001G025082E2LogArgument : Rat := ((271921545529372064552163915403062289126241 : Rat) / 1570410287297381224857460033634556025000000)
def q11EdgeS001G025082E2AtanArgument : Rat := ((501205109170449921329 : Rat) / 143927009525000000000)
theorem q11EdgeS001G025082E2U_exact : q11EdgeS001G025082X - 2 = q11EdgeS001G025082E2U := by
  have hBridge1 : q11EdgeS001G025082X = N3.frac (3007525349919729131329) (1253160120374639605000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007525349919729131329 : Int) * 1 - (2 : Int) * 1253160120374639605000) * (1253160120374639605000 : Int) = (501205109170449921329 : Int) * 1253160120374639605000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G025082X - (2 : Rat)) = N3.frac (501205109170449921329) (1253160120374639605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G025082E2U = N3.frac (501205109170449921329) (1253160120374639605000) := rfl
  have hInt9 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (501205109170449921329 : Int) * 1253160120374639605000 = (501205109170449921329 : Int) * 1253160120374639605000 := rfl
  have hBridge12 : (q11EdgeS001G025082X - (2 : Rat)) = q11EdgeS001G025082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G025082E2LogArgument_exact : q11EdgeS001G025082E2U ^ 2 + q11EdgeS001G025082Y ^ 2 = q11EdgeS001G025082E2LogArgument := by
  have hBridge1 : q11EdgeS001G025082E2U = N3.frac (501205109170449921329) (1253160120374639605000) := rfl
  have hInt2 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (501205109170449921329 : Int) * (501205109170449921329 : Int) * (1570410287297381224857460033634556025000000 : Int) = (251206561458562623826538915403062289126241 : Int) * 1253160120374639605000 * 1253160120374639605000 := rfl
  have hBridge6 : (q11EdgeS001G025082E2U * q11EdgeS001G025082E2U) = N3.frac (251206561458562623826538915403062289126241) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E2U ^ 2) = (q11EdgeS001G025082E2U * q11EdgeS001G025082E2U) := pow_two q11EdgeS001G025082E2U
  have hBridge8 : (q11EdgeS001G025082E2U ^ 2) = N3.frac (251206561458562623826538915403062289126241) (1570410287297381224857460033634556025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt10 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62816411491895248994298401345382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28785401905000000 : Int) * (28785401905000000 : Int) * (62816411491895248994298401345382241 : Int) = (828599362832377629025000000000000 : Int) * 250632024074927921 * 250632024074927921 := rfl
  have hBridge14 : (q11EdgeS001G025082Y * q11EdgeS001G025082Y) = N3.frac (828599362832377629025000000000000) (62816411491895248994298401345382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G025082Y ^ 2) = (q11EdgeS001G025082Y * q11EdgeS001G025082Y) := pow_two q11EdgeS001G025082Y
  have hBridge16 : (q11EdgeS001G025082Y ^ 2) = N3.frac (828599362832377629025000000000000) (62816411491895248994298401345382241) := hBridge15.trans hBridge14
  have hInt17 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62816411491895248994298401345382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((251206561458562623826538915403062289126241 : Int) * 62816411491895248994298401345382241 + (828599362832377629025000000000000 : Int) * 1570410287297381224857460033634556025000000) * (1570410287297381224857460033634556025000000 : Int) = (271921545529372064552163915403062289126241 : Int) * 1570410287297381224857460033634556025000000 * 62816411491895248994298401345382241 := rfl
  have hBridge21 : ((q11EdgeS001G025082E2U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = N3.frac (271921545529372064552163915403062289126241) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G025082E2LogArgument = N3.frac (271921545529372064552163915403062289126241) (1570410287297381224857460033634556025000000) := rfl
  have hInt23 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (271921545529372064552163915403062289126241 : Int) * 1570410287297381224857460033634556025000000 = (271921545529372064552163915403062289126241 : Int) * 1570410287297381224857460033634556025000000 := rfl
  have hBridge26 : ((q11EdgeS001G025082E2U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = q11EdgeS001G025082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G025082E2AtanArgument_exact : q11EdgeS001G025082E2U / q11EdgeS001G025082Y = q11EdgeS001G025082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G025082E2U = N3.frac (501205109170449921329) (1253160120374639605000) := rfl
  have hBridge2 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28785401905000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (501205109170449921329 : Int) * 250632024074927921 * (143927009525000000000 : Int) = (501205109170449921329 : Int) * 1253160120374639605000 * (28785401905000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G025082E2U / q11EdgeS001G025082Y) = N3.frac (501205109170449921329) (143927009525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G025082E2AtanArgument = N3.frac (501205109170449921329) (143927009525000000000) := rfl
  have hInt10 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (501205109170449921329 : Int) * 143927009525000000000 = (501205109170449921329 : Int) * 143927009525000000000 := rfl
  have hBridge13 : (q11EdgeS001G025082E2U / q11EdgeS001G025082Y) = q11EdgeS001G025082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G025082E2LogK : Int := -2
def q11EdgeS001G025082E2LogDown : Rat := ((761535768253 : Rat) / 1099511627776)
def q11EdgeS001G025082E2LogUp : Rat := ((380767884127 : Rat) / 549755813888)
def q11EdgeS001G025082E2LogY : Rat := ((-337975859523 : Rat) / 1861047396029)
theorem q11EdgeS001G025082E2LogK_exact : logRed q11EdgeS001G025082E2LogArgument = q11EdgeS001G025082E2LogK := by
  have hBridge1 : q11EdgeS001G025082E2LogArgument = N3.frac (271921545529372064552163915403062289126241) (1570410287297381224857460033634556025000000) := rfl
  have hInt2 : (1570410287297381224857460033634556025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-429276715627941574223708825984405126852639 : Int) * 271921545529372064552163915403062289126241 + (74330631248098851178622500513431406078307 : Int) * 1570410287297381224857460033634556025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G025082E2LogArgument.num = (271921545529372064552163915403062289126241 : Int) ∧ q11EdgeS001G025082E2LogArgument.den = (1570410287297381224857460033634556025000000 : Nat) := N3.canonical hInt2 (-429276715627941574223708825984405126852639) (74330631248098851178622500513431406078307) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 271921545529372064552163915403062289126241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (271921545529372064552163915403062289126241 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 271921545529372064552163915403062289126241 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1570410287297381224857460033634556025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1570410287297381224857460033634556025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1570410287297381224857460033634556025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (196301285912172653107182504204319503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (271921545529372064552163915403062289126241 : Int) * 8 * (196301285912172653107182504204319503125000 : Int) = (271921545529372064552163915403062289126241 : Int) * 1570410287297381224857460033634556025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G025082E2LogArgument / pow2z (-3 : Int)) = N3.frac (271921545529372064552163915403062289126241) (196301285912172653107182504204319503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (196301285912172653107182504204319503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196301285912172653107182504204319503124999 rfl
  have hInt42 : (4 : Int) * 196301285912172653107182504204319503125000 < (271921545529372064552163915403062289126241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30559492939425581227761729391908854878722 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G025082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G025082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G025082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 271921545529372064552163915403062289126241 : Int) - (Nat.log2 1570410287297381224857460033634556025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G025082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G025082E2LogDown_exact : rdn (q11EdgeS001G025082E2LogArgument / pow2z q11EdgeS001G025082E2LogK) = q11EdgeS001G025082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G025082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G025082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G025082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G025082E2LogArgument = N3.frac (271921545529372064552163915403062289126241) (1570410287297381224857460033634556025000000) := rfl
  have hInt11 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (392602571824345306214365008408639006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (271921545529372064552163915403062289126241 : Int) * 4 * (392602571824345306214365008408639006250000 : Int) = (271921545529372064552163915403062289126241 : Int) * 1570410287297381224857460033634556025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G025082E2LogArgument / pow2z q11EdgeS001G025082E2LogK) = N3.frac (271921545529372064552163915403062289126241) (392602571824345306214365008408639006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (392602571824345306214365008408639006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (761535768253 : Int) * 392602571824345306214365008408639006250000 ≤ (271921545529372064552163915403062289126241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9159778180503304956866065577768084820016 rfl
  have hInt19 : (271921545529372064552163915403062289126241 : Int) * 1099511627776 < ((761535768253 : Int)+1) * 392602571824345306214365008408639006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383442793643842001257498942830870921429983 rfl
  have hBridge20 : (rdn (q11EdgeS001G025082E2LogArgument / pow2z q11EdgeS001G025082E2LogK)) = N3.frac (761535768253) 1099511627776 := root129_rdn_cert (761535768253 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G025082E2LogDown = N3.frac (761535768253) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (761535768253 : Int) * 1099511627776 = (761535768253 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G025082E2LogArgument / pow2z q11EdgeS001G025082E2LogK)) = q11EdgeS001G025082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G025082E2LogUp_exact : rup (q11EdgeS001G025082E2LogArgument / pow2z q11EdgeS001G025082E2LogK) = q11EdgeS001G025082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS001G025082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G025082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G025082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G025082E2LogArgument = N3.frac (271921545529372064552163915403062289126241) (1570410287297381224857460033634556025000000) := rfl
  have hInt18 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (392602571824345306214365008408639006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (271921545529372064552163915403062289126241 : Int) * 4 * (392602571824345306214365008408639006250000 : Int) = (271921545529372064552163915403062289126241 : Int) * 1570410287297381224857460033634556025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G025082E2LogArgument / pow2z q11EdgeS001G025082E2LogK) = N3.frac (271921545529372064552163915403062289126241) (392602571824345306214365008408639006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (392602571824345306214365008408639006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((761535768254 : Int)-1) * 392602571824345306214365008408639006250000 < (271921545529372064552163915403062289126241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9159778180503304956866065577768084820015 rfl
  have hInt26 : (271921545529372064552163915403062289126241 : Int) * 1099511627776 ≤ (761535768254 : Int) * 392602571824345306214365008408639006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383442793643842001257498942830870921429984 rfl
  have hBridge27 : (rup (q11EdgeS001G025082E2LogArgument / pow2z q11EdgeS001G025082E2LogK)) = N3.frac (761535768254) 1099511627776 := root129_rup_cert (761535768254 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G025082E2LogUp = N3.frac (380767884127) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (761535768254 : Int) * 549755813888 = (380767884127 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G025082E2LogArgument / pow2z q11EdgeS001G025082E2LogK)) = q11EdgeS001G025082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G025082E2LogY_exact : logCoordinate q11EdgeS001G025082E2LogDown = q11EdgeS001G025082E2LogY := by
  have hBridge1 : q11EdgeS001G025082E2LogDown = N3.frac (761535768253) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((761535768253 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-337975859523 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G025082E2LogDown - (1 : Rat)) = N3.frac (-337975859523) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((761535768253 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1861047396029 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G025082E2LogDown + (1 : Rat)) = N3.frac (1861047396029) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-337975859523 : Int) * 1099511627776 * (1861047396029 : Int) = (-337975859523 : Int) * 1099511627776 * (1861047396029 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G025082E2LogDown - (1 : Rat)) / (q11EdgeS001G025082E2LogDown + (1 : Rat))) = N3.frac (-337975859523) (1861047396029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G025082E2LogDown = ((q11EdgeS001G025082E2LogDown - (1 : Rat)) / (q11EdgeS001G025082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G025082E2LogDown = N3.frac (-337975859523) (1861047396029) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G025082E2LogY = N3.frac (-337975859523) (1861047396029) := rfl
  have hInt23 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-337975859523 : Int) * 1861047396029 = (-337975859523 : Int) * 1861047396029 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G025082E2LogDown = q11EdgeS001G025082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G025082E2LogH0 : Rat := ((194034573279191614526136494894514792561791872266965515623487755620768610269847910265061180172946212722710392295230922666380012 : Rat) / 191882366367998727438080459546581297086942388862330376149380260789878991820272540688710726417864402297253020530779789447977385)
def q11EdgeS001G025082E2LogH1 : Rat := ((56524133572458153725822178266690366726823464560752889053872107830229620885796501248401368695210228289 : Rat) / 166203992934336415401534460067449023679717591959778114783754834173689328015380908075601990277050329955)
def q11EdgeS001G025082E2LogH2 : Rat := ((3276504662790283574120054992840656837959211545638690303698595353666813936992 : Rat) / 15995776642966254794667609276811873060505774262051581916520314862328996218585)
def q11EdgeS001G025082E2LogH3 : Rat := ((135430104331696882887090868984627795852850188814695 : Rat) / 923677701940956747481957432816572590023924168012637)
def q11EdgeS001G025082E2LogH4 : Rat := ((39126520647512332882745012 : Rat) / 342886243616365834931915259)
def q11EdgeS001G025082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082E2LogP1 : Rat := ((114227681620310629787529 : Rat) / 3463497410266321564968841)
def q11EdgeS001G025082E2LogP2 : Rat := ((13047963248351050865343198207898860311683925841 : Rat) / 11995814310921516201064382244371072597713300883281)
def q11EdgeS001G025082E2LogP3 : Rat := ((1490438591726157914290369824514331014092870403585578371020194422636889 : Rat) / 41547471799912350116019764355355514442872140940393719263689129512542847321)
def q11EdgeS001G025082E2LogP4 : Rat := ((170249344930319707082476530956945793576491853231217596026592523788624858483752147657987557281 : Rat) / 143899560982109450564099099625496990198889690008465900245675181102761322957039747251603454785324961)
def q11EdgeS001G025082E2LogP5 : Rat := ((19447187968767005103271444903193149237544037590324727761245800434763023102797916683565726965741278985097922746948649 : Rat) / 498395756799996694644364829991120252173876334707351626362026651402283095637071534256391497189258187785072780599428024540201)
def q11EdgeS001G025082E2LogP6 : Rat := ((2221407195706652838764180448722653640104417794518231687871224025954758733964498931821519981371383329294836883414931784961275294871943598321 : Rat) / 1726192412964511977834123458095718579348537872843653547502406918907664194873130649053804050504175796063134651366681581171348831209117157917916877041)
theorem q11EdgeS001G025082E2LogH6_exact : hsum (q11EdgeS001G025082E2LogY ^ 2) 6 0 = q11EdgeS001G025082E2LogH6 := by
  have hBridge1 : q11EdgeS001G025082E2LogY = N3.frac (-337975859523) (1861047396029) := rfl
  have hInt2 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337975859523 : Int) * (-337975859523 : Int) * (3463497410266321564968841 : Int) = (114227681620310629787529 : Int) * 1861047396029 * 1861047396029 := rfl
  have hBridge6 : (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) = N3.frac (114227681620310629787529) (3463497410266321564968841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E2LogY ^ 2) = (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) := pow_two q11EdgeS001G025082E2LogY
  have hBridge8 : (q11EdgeS001G025082E2LogY ^ 2) = N3.frac (114227681620310629787529) (3463497410266321564968841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G025082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G025082E2LogH5_exact : hsum (q11EdgeS001G025082E2LogY ^ 2) 5 1 = q11EdgeS001G025082E2LogH5 := by
  have hBridge1 : q11EdgeS001G025082E2LogY = N3.frac (-337975859523) (1861047396029) := rfl
  have hInt2 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337975859523 : Int) * (-337975859523 : Int) * (3463497410266321564968841 : Int) = (114227681620310629787529 : Int) * 1861047396029 * 1861047396029 := rfl
  have hBridge6 : (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) = N3.frac (114227681620310629787529) (3463497410266321564968841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E2LogY ^ 2) = (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) := pow_two q11EdgeS001G025082E2LogY
  have hBridge8 : (q11EdgeS001G025082E2LogY ^ 2) = N3.frac (114227681620310629787529) (3463497410266321564968841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114227681620310629787529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3463497410266321564968841 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G025082E2LogY ^ 2) * q11EdgeS001G025082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082E2LogY ^ 2) * q11EdgeS001G025082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082E2LogY ^ 2) * q11EdgeS001G025082E2LogH6)) = q11EdgeS001G025082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082E2LogY ^ 2) 5 0 q11EdgeS001G025082E2LogH6 q11EdgeS001G025082E2LogH5 q11EdgeS001G025082E2LogH6_exact hBridge32
theorem q11EdgeS001G025082E2LogH4_exact : hsum (q11EdgeS001G025082E2LogY ^ 2) 4 2 = q11EdgeS001G025082E2LogH4 := by
  have hBridge1 : q11EdgeS001G025082E2LogY = N3.frac (-337975859523) (1861047396029) := rfl
  have hInt2 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337975859523 : Int) * (-337975859523 : Int) * (3463497410266321564968841 : Int) = (114227681620310629787529 : Int) * 1861047396029 * 1861047396029 := rfl
  have hBridge6 : (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) = N3.frac (114227681620310629787529) (3463497410266321564968841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E2LogY ^ 2) = (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) := pow_two q11EdgeS001G025082E2LogY
  have hBridge8 : (q11EdgeS001G025082E2LogY ^ 2) = N3.frac (114227681620310629787529) (3463497410266321564968841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082E2LogH4 = N3.frac (39126520647512332882745012) (342886243616365834931915259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38098471512929537214657251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114227681620310629787529 : Int) * (1 : Int) * (38098471512929537214657251 : Int) = (114227681620310629787529 : Int) * 3463497410266321564968841 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G025082E2LogY ^ 2) * q11EdgeS001G025082E2LogH5) = N3.frac (114227681620310629787529) (38098471512929537214657251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38098471512929537214657251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (342886243616365834931915259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38098471512929537214657251 + (114227681620310629787529 : Int) * 9) * (342886243616365834931915259 : Int) = (39126520647512332882745012 : Int) * 9 * 38098471512929537214657251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082E2LogY ^ 2) * q11EdgeS001G025082E2LogH5)) = N3.frac (39126520647512332882745012) (342886243616365834931915259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (342886243616365834931915259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (342886243616365834931915259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39126520647512332882745012 : Int) * 342886243616365834931915259 = (39126520647512332882745012 : Int) * 342886243616365834931915259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082E2LogY ^ 2) * q11EdgeS001G025082E2LogH5)) = q11EdgeS001G025082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082E2LogY ^ 2) 4 1 q11EdgeS001G025082E2LogH5 q11EdgeS001G025082E2LogH4 q11EdgeS001G025082E2LogH5_exact hBridge32
theorem q11EdgeS001G025082E2LogH3_exact : hsum (q11EdgeS001G025082E2LogY ^ 2) 3 3 = q11EdgeS001G025082E2LogH3 := by
  have hBridge1 : q11EdgeS001G025082E2LogY = N3.frac (-337975859523) (1861047396029) := rfl
  have hInt2 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337975859523 : Int) * (-337975859523 : Int) * (3463497410266321564968841 : Int) = (114227681620310629787529 : Int) * 1861047396029 * 1861047396029 := rfl
  have hBridge6 : (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) = N3.frac (114227681620310629787529) (3463497410266321564968841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E2LogY ^ 2) = (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) := pow_two q11EdgeS001G025082E2LogY
  have hBridge8 : (q11EdgeS001G025082E2LogY ^ 2) = N3.frac (114227681620310629787529) (3463497410266321564968841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082E2LogH3 = N3.frac (135430104331696882887090868984627795852850188814695) (923677701940956747481957432816572590023924168012637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082E2LogH4 = N3.frac (39126520647512332882745012) (342886243616365834931915259) := rfl
  have hInt19 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (342886243616365834931915259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131953957420136678211708204688081798574846309716091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114227681620310629787529 : Int) * (39126520647512332882745012 : Int) * (131953957420136678211708204688081798574846309716091 : Int) = (496592415937172096483237756649428182571982728372 : Int) * 3463497410266321564968841 * 342886243616365834931915259 := rfl
  have hBridge23 : ((q11EdgeS001G025082E2LogY ^ 2) * q11EdgeS001G025082E2LogH4) = N3.frac (496592415937172096483237756649428182571982728372) (131953957420136678211708204688081798574846309716091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131953957420136678211708204688081798574846309716091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (923677701940956747481957432816572590023924168012637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 131953957420136678211708204688081798574846309716091 + (496592415937172096483237756649428182571982728372 : Int) * 7) * (923677701940956747481957432816572590023924168012637 : Int) = (135430104331696882887090868984627795852850188814695 : Int) * 7 * 131953957420136678211708204688081798574846309716091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082E2LogY ^ 2) * q11EdgeS001G025082E2LogH4)) = N3.frac (135430104331696882887090868984627795852850188814695) (923677701940956747481957432816572590023924168012637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (923677701940956747481957432816572590023924168012637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (923677701940956747481957432816572590023924168012637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (135430104331696882887090868984627795852850188814695 : Int) * 923677701940956747481957432816572590023924168012637 = (135430104331696882887090868984627795852850188814695 : Int) * 923677701940956747481957432816572590023924168012637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082E2LogY ^ 2) * q11EdgeS001G025082E2LogH4)) = q11EdgeS001G025082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082E2LogY ^ 2) 3 2 q11EdgeS001G025082E2LogH4 q11EdgeS001G025082E2LogH3 q11EdgeS001G025082E2LogH4_exact hBridge32
theorem q11EdgeS001G025082E2LogH2_exact : hsum (q11EdgeS001G025082E2LogY ^ 2) 2 4 = q11EdgeS001G025082E2LogH2 := by
  have hBridge1 : q11EdgeS001G025082E2LogY = N3.frac (-337975859523) (1861047396029) := rfl
  have hInt2 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337975859523 : Int) * (-337975859523 : Int) * (3463497410266321564968841 : Int) = (114227681620310629787529 : Int) * 1861047396029 * 1861047396029 := rfl
  have hBridge6 : (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) = N3.frac (114227681620310629787529) (3463497410266321564968841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E2LogY ^ 2) = (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) := pow_two q11EdgeS001G025082E2LogY
  have hBridge8 : (q11EdgeS001G025082E2LogY ^ 2) = N3.frac (114227681620310629787529) (3463497410266321564968841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082E2LogH2 = N3.frac (3276504662790283574120054992840656837959211545638690303698595353666813936992) (15995776642966254794667609276811873060505774262051581916520314862328996218585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082E2LogH3 = N3.frac (135430104331696882887090868984627795852850188814695) (923677701940956747481957432816572590023924168012637) := rfl
  have hInt19 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (923677701940956747481957432816572590023924168012637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3199155328593250958933521855362374612101154852410316383304062972465799243717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114227681620310629787529 : Int) * (135430104331696882887090868984627795852850188814695 : Int) * (3199155328593250958933521855362374612101154852410316383304062972465799243717 : Int) = (15469866839406523037306627495656445171611338645674784078906476240202938655 : Int) * 3463497410266321564968841 * 923677701940956747481957432816572590023924168012637 := rfl
  have hBridge23 : ((q11EdgeS001G025082E2LogY ^ 2) * q11EdgeS001G025082E2LogH3) = N3.frac (15469866839406523037306627495656445171611338645674784078906476240202938655) (3199155328593250958933521855362374612101154852410316383304062972465799243717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3199155328593250958933521855362374612101154852410316383304062972465799243717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15995776642966254794667609276811873060505774262051581916520314862328996218585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3199155328593250958933521855362374612101154852410316383304062972465799243717 + (15469866839406523037306627495656445171611338645674784078906476240202938655 : Int) * 5) * (15995776642966254794667609276811873060505774262051581916520314862328996218585 : Int) = (3276504662790283574120054992840656837959211545638690303698595353666813936992 : Int) * 5 * 3199155328593250958933521855362374612101154852410316383304062972465799243717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082E2LogY ^ 2) * q11EdgeS001G025082E2LogH3)) = N3.frac (3276504662790283574120054992840656837959211545638690303698595353666813936992) (15995776642966254794667609276811873060505774262051581916520314862328996218585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15995776642966254794667609276811873060505774262051581916520314862328996218585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15995776642966254794667609276811873060505774262051581916520314862328996218585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3276504662790283574120054992840656837959211545638690303698595353666813936992 : Int) * 15995776642966254794667609276811873060505774262051581916520314862328996218585 = (3276504662790283574120054992840656837959211545638690303698595353666813936992 : Int) * 15995776642966254794667609276811873060505774262051581916520314862328996218585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082E2LogY ^ 2) * q11EdgeS001G025082E2LogH3)) = q11EdgeS001G025082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082E2LogY ^ 2) 2 3 q11EdgeS001G025082E2LogH3 q11EdgeS001G025082E2LogH2 q11EdgeS001G025082E2LogH3_exact hBridge32
theorem q11EdgeS001G025082E2LogH1_exact : hsum (q11EdgeS001G025082E2LogY ^ 2) 1 5 = q11EdgeS001G025082E2LogH1 := by
  have hBridge1 : q11EdgeS001G025082E2LogY = N3.frac (-337975859523) (1861047396029) := rfl
  have hInt2 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337975859523 : Int) * (-337975859523 : Int) * (3463497410266321564968841 : Int) = (114227681620310629787529 : Int) * 1861047396029 * 1861047396029 := rfl
  have hBridge6 : (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) = N3.frac (114227681620310629787529) (3463497410266321564968841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E2LogY ^ 2) = (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) := pow_two q11EdgeS001G025082E2LogY
  have hBridge8 : (q11EdgeS001G025082E2LogY ^ 2) = N3.frac (114227681620310629787529) (3463497410266321564968841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082E2LogH1 = N3.frac (56524133572458153725822178266690366726823464560752889053872107830229620885796501248401368695210228289) (166203992934336415401534460067449023679717591959778114783754834173689328015380908075601990277050329955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082E2LogH2 = N3.frac (3276504662790283574120054992840656837959211545638690303698595353666813936992) (15995776642966254794667609276811873060505774262051581916520314862328996218585) := rfl
  have hInt19 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15995776642966254794667609276811873060505774262051581916520314862328996218585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55401330978112138467178153355816341226572530653259371594584944724563109338460302691867330092350109985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114227681620310629787529 : Int) * (3276504662790283574120054992840656837959211545638690303698595353666813936992 : Int) * (55401330978112138467178153355816341226572530653259371594584944724563109338460302691867330092350109985 : Int) = (374267531448671752881341636958008500083644635831172486429054368555503849112066185511346200953372768 : Int) * 3463497410266321564968841 * 15995776642966254794667609276811873060505774262051581916520314862328996218585 := rfl
  have hBridge23 : ((q11EdgeS001G025082E2LogY ^ 2) * q11EdgeS001G025082E2LogH2) = N3.frac (374267531448671752881341636958008500083644635831172486429054368555503849112066185511346200953372768) (55401330978112138467178153355816341226572530653259371594584944724563109338460302691867330092350109985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55401330978112138467178153355816341226572530653259371594584944724563109338460302691867330092350109985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (166203992934336415401534460067449023679717591959778114783754834173689328015380908075601990277050329955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55401330978112138467178153355816341226572530653259371594584944724563109338460302691867330092350109985 + (374267531448671752881341636958008500083644635831172486429054368555503849112066185511346200953372768 : Int) * 3) * (166203992934336415401534460067449023679717591959778114783754834173689328015380908075601990277050329955 : Int) = (56524133572458153725822178266690366726823464560752889053872107830229620885796501248401368695210228289 : Int) * 3 * 55401330978112138467178153355816341226572530653259371594584944724563109338460302691867330092350109985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082E2LogY ^ 2) * q11EdgeS001G025082E2LogH2)) = N3.frac (56524133572458153725822178266690366726823464560752889053872107830229620885796501248401368695210228289) (166203992934336415401534460067449023679717591959778114783754834173689328015380908075601990277050329955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (166203992934336415401534460067449023679717591959778114783754834173689328015380908075601990277050329955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (166203992934336415401534460067449023679717591959778114783754834173689328015380908075601990277050329955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56524133572458153725822178266690366726823464560752889053872107830229620885796501248401368695210228289 : Int) * 166203992934336415401534460067449023679717591959778114783754834173689328015380908075601990277050329955 = (56524133572458153725822178266690366726823464560752889053872107830229620885796501248401368695210228289 : Int) * 166203992934336415401534460067449023679717591959778114783754834173689328015380908075601990277050329955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082E2LogY ^ 2) * q11EdgeS001G025082E2LogH2)) = q11EdgeS001G025082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082E2LogY ^ 2) 1 4 q11EdgeS001G025082E2LogH2 q11EdgeS001G025082E2LogH1 q11EdgeS001G025082E2LogH2_exact hBridge32
theorem q11EdgeS001G025082E2LogH0_exact : hsum (q11EdgeS001G025082E2LogY ^ 2) 0 6 = q11EdgeS001G025082E2LogH0 := by
  have hBridge1 : q11EdgeS001G025082E2LogY = N3.frac (-337975859523) (1861047396029) := rfl
  have hInt2 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337975859523 : Int) * (-337975859523 : Int) * (3463497410266321564968841 : Int) = (114227681620310629787529 : Int) * 1861047396029 * 1861047396029 := rfl
  have hBridge6 : (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) = N3.frac (114227681620310629787529) (3463497410266321564968841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E2LogY ^ 2) = (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) := pow_two q11EdgeS001G025082E2LogY
  have hBridge8 : (q11EdgeS001G025082E2LogY ^ 2) = N3.frac (114227681620310629787529) (3463497410266321564968841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082E2LogH0 = N3.frac (194034573279191614526136494894514792561791872266965515623487755620768610269847910265061180172946212722710392295230922666380012) (191882366367998727438080459546581297086942388862330376149380260789878991820272540688710726417864402297253020530779789447977385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082E2LogH1 = N3.frac (56524133572458153725822178266690366726823464560752889053872107830229620885796501248401368695210228289) (166203992934336415401534460067449023679717591959778114783754834173689328015380908075601990277050329955) := rfl
  have hInt19 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (166203992934336415401534460067449023679717591959778114783754834173689328015380908075601990277050329955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (191882366367998727438080459546581297086942388862330376149380260789878991820272540688710726417864402297253020530779789447977385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114227681620310629787529 : Int) * (56524133572458153725822178266690366726823464560752889053872107830229620885796501248401368695210228289 : Int) * (191882366367998727438080459546581297086942388862330376149380260789878991820272540688710726417864402297253020530779789447977385 : Int) = (2152206911192887088056035347933495474849483404635139474107494830889618449575369576350453755081810425457371764451133218402627 : Int) * 3463497410266321564968841 * 166203992934336415401534460067449023679717591959778114783754834173689328015380908075601990277050329955 := rfl
  have hBridge23 : ((q11EdgeS001G025082E2LogY ^ 2) * q11EdgeS001G025082E2LogH1) = N3.frac (2152206911192887088056035347933495474849483404635139474107494830889618449575369576350453755081810425457371764451133218402627) (191882366367998727438080459546581297086942388862330376149380260789878991820272540688710726417864402297253020530779789447977385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (191882366367998727438080459546581297086942388862330376149380260789878991820272540688710726417864402297253020530779789447977385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (191882366367998727438080459546581297086942388862330376149380260789878991820272540688710726417864402297253020530779789447977385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 191882366367998727438080459546581297086942388862330376149380260789878991820272540688710726417864402297253020530779789447977385 + (2152206911192887088056035347933495474849483404635139474107494830889618449575369576350453755081810425457371764451133218402627 : Int) * 1) * (191882366367998727438080459546581297086942388862330376149380260789878991820272540688710726417864402297253020530779789447977385 : Int) = (194034573279191614526136494894514792561791872266965515623487755620768610269847910265061180172946212722710392295230922666380012 : Int) * 1 * 191882366367998727438080459546581297086942388862330376149380260789878991820272540688710726417864402297253020530779789447977385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082E2LogY ^ 2) * q11EdgeS001G025082E2LogH1)) = N3.frac (194034573279191614526136494894514792561791872266965515623487755620768610269847910265061180172946212722710392295230922666380012) (191882366367998727438080459546581297086942388862330376149380260789878991820272540688710726417864402297253020530779789447977385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (191882366367998727438080459546581297086942388862330376149380260789878991820272540688710726417864402297253020530779789447977385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (191882366367998727438080459546581297086942388862330376149380260789878991820272540688710726417864402297253020530779789447977385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (194034573279191614526136494894514792561791872266965515623487755620768610269847910265061180172946212722710392295230922666380012 : Int) * 191882366367998727438080459546581297086942388862330376149380260789878991820272540688710726417864402297253020530779789447977385 = (194034573279191614526136494894514792561791872266965515623487755620768610269847910265061180172946212722710392295230922666380012 : Int) * 191882366367998727438080459546581297086942388862330376149380260789878991820272540688710726417864402297253020530779789447977385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082E2LogY ^ 2) * q11EdgeS001G025082E2LogH1)) = q11EdgeS001G025082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082E2LogY ^ 2) 0 5 q11EdgeS001G025082E2LogH1 q11EdgeS001G025082E2LogH0 q11EdgeS001G025082E2LogH1_exact hBridge32
theorem q11EdgeS001G025082E2LogP0_exact : (q11EdgeS001G025082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G025082E2LogP0 := by
  have hBridge1 : q11EdgeS001G025082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G025082E2LogP1_exact : (q11EdgeS001G025082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G025082E2LogP1 := by
  have hBridge1 : q11EdgeS001G025082E2LogP1 = N3.frac (114227681620310629787529) (3463497410266321564968841) := rfl
  have hBridge2 : q11EdgeS001G025082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082E2LogY = N3.frac (-337975859523) (1861047396029) := rfl
  have hInt4 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-337975859523 : Int) * (-337975859523 : Int) * (3463497410266321564968841 : Int) = (114227681620310629787529 : Int) * 1861047396029 * 1861047396029 := rfl
  have hBridge8 : (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) = N3.frac (114227681620310629787529) (3463497410266321564968841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082E2LogY ^ 2) = (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) := pow_two q11EdgeS001G025082E2LogY
  have hBridge10 : (q11EdgeS001G025082E2LogY ^ 2) = N3.frac (114227681620310629787529) (3463497410266321564968841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (114227681620310629787529 : Int) * (3463497410266321564968841 : Int) = (114227681620310629787529 : Int) * 1 * 3463497410266321564968841 := rfl
  have hBridge15 : (q11EdgeS001G025082E2LogP0 * (q11EdgeS001G025082E2LogY ^ 2)) = N3.frac (114227681620310629787529) (3463497410266321564968841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114227681620310629787529 : Int) * 3463497410266321564968841 = (114227681620310629787529 : Int) * 3463497410266321564968841 := rfl
  have hBridge19 : (q11EdgeS001G025082E2LogP0 * (q11EdgeS001G025082E2LogY ^ 2)) = q11EdgeS001G025082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082E2LogY ^ 2) 0 q11EdgeS001G025082E2LogP0 q11EdgeS001G025082E2LogP1 q11EdgeS001G025082E2LogP0_exact hBridge19
theorem q11EdgeS001G025082E2LogP2_exact : (q11EdgeS001G025082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G025082E2LogP2 := by
  have hBridge1 : q11EdgeS001G025082E2LogP2 = N3.frac (13047963248351050865343198207898860311683925841) (11995814310921516201064382244371072597713300883281) := rfl
  have hBridge2 : q11EdgeS001G025082E2LogP1 = N3.frac (114227681620310629787529) (3463497410266321564968841) := rfl
  have hBridge3 : q11EdgeS001G025082E2LogY = N3.frac (-337975859523) (1861047396029) := rfl
  have hInt4 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-337975859523 : Int) * (-337975859523 : Int) * (3463497410266321564968841 : Int) = (114227681620310629787529 : Int) * 1861047396029 * 1861047396029 := rfl
  have hBridge8 : (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) = N3.frac (114227681620310629787529) (3463497410266321564968841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082E2LogY ^ 2) = (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) := pow_two q11EdgeS001G025082E2LogY
  have hBridge10 : (q11EdgeS001G025082E2LogY ^ 2) = N3.frac (114227681620310629787529) (3463497410266321564968841) := hBridge9.trans hBridge8
  have hInt11 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11995814310921516201064382244371072597713300883281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (114227681620310629787529 : Int) * (114227681620310629787529 : Int) * (11995814310921516201064382244371072597713300883281 : Int) = (13047963248351050865343198207898860311683925841 : Int) * 3463497410266321564968841 * 3463497410266321564968841 := rfl
  have hBridge15 : (q11EdgeS001G025082E2LogP1 * (q11EdgeS001G025082E2LogY ^ 2)) = N3.frac (13047963248351050865343198207898860311683925841) (11995814310921516201064382244371072597713300883281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11995814310921516201064382244371072597713300883281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11995814310921516201064382244371072597713300883281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13047963248351050865343198207898860311683925841 : Int) * 11995814310921516201064382244371072597713300883281 = (13047963248351050865343198207898860311683925841 : Int) * 11995814310921516201064382244371072597713300883281 := rfl
  have hBridge19 : (q11EdgeS001G025082E2LogP1 * (q11EdgeS001G025082E2LogY ^ 2)) = q11EdgeS001G025082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082E2LogY ^ 2) 1 q11EdgeS001G025082E2LogP1 q11EdgeS001G025082E2LogP2 q11EdgeS001G025082E2LogP1_exact hBridge19
theorem q11EdgeS001G025082E2LogP3_exact : (q11EdgeS001G025082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G025082E2LogP3 := by
  have hBridge1 : q11EdgeS001G025082E2LogP3 = N3.frac (1490438591726157914290369824514331014092870403585578371020194422636889) (41547471799912350116019764355355514442872140940393719263689129512542847321) := rfl
  have hBridge2 : q11EdgeS001G025082E2LogP2 = N3.frac (13047963248351050865343198207898860311683925841) (11995814310921516201064382244371072597713300883281) := rfl
  have hBridge3 : q11EdgeS001G025082E2LogY = N3.frac (-337975859523) (1861047396029) := rfl
  have hInt4 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-337975859523 : Int) * (-337975859523 : Int) * (3463497410266321564968841 : Int) = (114227681620310629787529 : Int) * 1861047396029 * 1861047396029 := rfl
  have hBridge8 : (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) = N3.frac (114227681620310629787529) (3463497410266321564968841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082E2LogY ^ 2) = (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) := pow_two q11EdgeS001G025082E2LogY
  have hBridge10 : (q11EdgeS001G025082E2LogY ^ 2) = N3.frac (114227681620310629787529) (3463497410266321564968841) := hBridge9.trans hBridge8
  have hInt11 : (11995814310921516201064382244371072597713300883281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41547471799912350116019764355355514442872140940393719263689129512542847321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13047963248351050865343198207898860311683925841 : Int) * (114227681620310629787529 : Int) * (41547471799912350116019764355355514442872140940393719263689129512542847321 : Int) = (1490438591726157914290369824514331014092870403585578371020194422636889 : Int) * 11995814310921516201064382244371072597713300883281 * 3463497410266321564968841 := rfl
  have hBridge15 : (q11EdgeS001G025082E2LogP2 * (q11EdgeS001G025082E2LogY ^ 2)) = N3.frac (1490438591726157914290369824514331014092870403585578371020194422636889) (41547471799912350116019764355355514442872140940393719263689129512542847321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41547471799912350116019764355355514442872140940393719263689129512542847321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41547471799912350116019764355355514442872140940393719263689129512542847321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1490438591726157914290369824514331014092870403585578371020194422636889 : Int) * 41547471799912350116019764355355514442872140940393719263689129512542847321 = (1490438591726157914290369824514331014092870403585578371020194422636889 : Int) * 41547471799912350116019764355355514442872140940393719263689129512542847321 := rfl
  have hBridge19 : (q11EdgeS001G025082E2LogP2 * (q11EdgeS001G025082E2LogY ^ 2)) = q11EdgeS001G025082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082E2LogY ^ 2) 2 q11EdgeS001G025082E2LogP2 q11EdgeS001G025082E2LogP3 q11EdgeS001G025082E2LogP2_exact hBridge19
theorem q11EdgeS001G025082E2LogP4_exact : (q11EdgeS001G025082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G025082E2LogP4 := by
  have hBridge1 : q11EdgeS001G025082E2LogP4 = N3.frac (170249344930319707082476530956945793576491853231217596026592523788624858483752147657987557281) (143899560982109450564099099625496990198889690008465900245675181102761322957039747251603454785324961) := rfl
  have hBridge2 : q11EdgeS001G025082E2LogP3 = N3.frac (1490438591726157914290369824514331014092870403585578371020194422636889) (41547471799912350116019764355355514442872140940393719263689129512542847321) := rfl
  have hBridge3 : q11EdgeS001G025082E2LogY = N3.frac (-337975859523) (1861047396029) := rfl
  have hInt4 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-337975859523 : Int) * (-337975859523 : Int) * (3463497410266321564968841 : Int) = (114227681620310629787529 : Int) * 1861047396029 * 1861047396029 := rfl
  have hBridge8 : (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) = N3.frac (114227681620310629787529) (3463497410266321564968841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082E2LogY ^ 2) = (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) := pow_two q11EdgeS001G025082E2LogY
  have hBridge10 : (q11EdgeS001G025082E2LogY ^ 2) = N3.frac (114227681620310629787529) (3463497410266321564968841) := hBridge9.trans hBridge8
  have hInt11 : (41547471799912350116019764355355514442872140940393719263689129512542847321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (143899560982109450564099099625496990198889690008465900245675181102761322957039747251603454785324961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1490438591726157914290369824514331014092870403585578371020194422636889 : Int) * (114227681620310629787529 : Int) * (143899560982109450564099099625496990198889690008465900245675181102761322957039747251603454785324961 : Int) = (170249344930319707082476530956945793576491853231217596026592523788624858483752147657987557281 : Int) * 41547471799912350116019764355355514442872140940393719263689129512542847321 * 3463497410266321564968841 := rfl
  have hBridge15 : (q11EdgeS001G025082E2LogP3 * (q11EdgeS001G025082E2LogY ^ 2)) = N3.frac (170249344930319707082476530956945793576491853231217596026592523788624858483752147657987557281) (143899560982109450564099099625496990198889690008465900245675181102761322957039747251603454785324961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (143899560982109450564099099625496990198889690008465900245675181102761322957039747251603454785324961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (143899560982109450564099099625496990198889690008465900245675181102761322957039747251603454785324961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170249344930319707082476530956945793576491853231217596026592523788624858483752147657987557281 : Int) * 143899560982109450564099099625496990198889690008465900245675181102761322957039747251603454785324961 = (170249344930319707082476530956945793576491853231217596026592523788624858483752147657987557281 : Int) * 143899560982109450564099099625496990198889690008465900245675181102761322957039747251603454785324961 := rfl
  have hBridge19 : (q11EdgeS001G025082E2LogP3 * (q11EdgeS001G025082E2LogY ^ 2)) = q11EdgeS001G025082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082E2LogY ^ 2) 3 q11EdgeS001G025082E2LogP3 q11EdgeS001G025082E2LogP4 q11EdgeS001G025082E2LogP3_exact hBridge19
theorem q11EdgeS001G025082E2LogP5_exact : (q11EdgeS001G025082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G025082E2LogP5 := by
  have hBridge1 : q11EdgeS001G025082E2LogP5 = N3.frac (19447187968767005103271444903193149237544037590324727761245800434763023102797916683565726965741278985097922746948649) (498395756799996694644364829991120252173876334707351626362026651402283095637071534256391497189258187785072780599428024540201) := rfl
  have hBridge2 : q11EdgeS001G025082E2LogP4 = N3.frac (170249344930319707082476530956945793576491853231217596026592523788624858483752147657987557281) (143899560982109450564099099625496990198889690008465900245675181102761322957039747251603454785324961) := rfl
  have hBridge3 : q11EdgeS001G025082E2LogY = N3.frac (-337975859523) (1861047396029) := rfl
  have hInt4 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-337975859523 : Int) * (-337975859523 : Int) * (3463497410266321564968841 : Int) = (114227681620310629787529 : Int) * 1861047396029 * 1861047396029 := rfl
  have hBridge8 : (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) = N3.frac (114227681620310629787529) (3463497410266321564968841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082E2LogY ^ 2) = (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) := pow_two q11EdgeS001G025082E2LogY
  have hBridge10 : (q11EdgeS001G025082E2LogY ^ 2) = N3.frac (114227681620310629787529) (3463497410266321564968841) := hBridge9.trans hBridge8
  have hInt11 : (143899560982109450564099099625496990198889690008465900245675181102761322957039747251603454785324961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (498395756799996694644364829991120252173876334707351626362026651402283095637071534256391497189258187785072780599428024540201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (170249344930319707082476530956945793576491853231217596026592523788624858483752147657987557281 : Int) * (114227681620310629787529 : Int) * (498395756799996694644364829991120252173876334707351626362026651402283095637071534256391497189258187785072780599428024540201 : Int) = (19447187968767005103271444903193149237544037590324727761245800434763023102797916683565726965741278985097922746948649 : Int) * 143899560982109450564099099625496990198889690008465900245675181102761322957039747251603454785324961 * 3463497410266321564968841 := rfl
  have hBridge15 : (q11EdgeS001G025082E2LogP4 * (q11EdgeS001G025082E2LogY ^ 2)) = N3.frac (19447187968767005103271444903193149237544037590324727761245800434763023102797916683565726965741278985097922746948649) (498395756799996694644364829991120252173876334707351626362026651402283095637071534256391497189258187785072780599428024540201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (498395756799996694644364829991120252173876334707351626362026651402283095637071534256391497189258187785072780599428024540201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (498395756799996694644364829991120252173876334707351626362026651402283095637071534256391497189258187785072780599428024540201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19447187968767005103271444903193149237544037590324727761245800434763023102797916683565726965741278985097922746948649 : Int) * 498395756799996694644364829991120252173876334707351626362026651402283095637071534256391497189258187785072780599428024540201 = (19447187968767005103271444903193149237544037590324727761245800434763023102797916683565726965741278985097922746948649 : Int) * 498395756799996694644364829991120252173876334707351626362026651402283095637071534256391497189258187785072780599428024540201 := rfl
  have hBridge19 : (q11EdgeS001G025082E2LogP4 * (q11EdgeS001G025082E2LogY ^ 2)) = q11EdgeS001G025082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082E2LogY ^ 2) 4 q11EdgeS001G025082E2LogP4 q11EdgeS001G025082E2LogP5 q11EdgeS001G025082E2LogP4_exact hBridge19
theorem q11EdgeS001G025082E2LogP6_exact : (q11EdgeS001G025082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G025082E2LogP6 := by
  have hBridge1 : q11EdgeS001G025082E2LogP6 = N3.frac (2221407195706652838764180448722653640104417794518231687871224025954758733964498931821519981371383329294836883414931784961275294871943598321) (1726192412964511977834123458095718579348537872843653547502406918907664194873130649053804050504175796063134651366681581171348831209117157917916877041) := rfl
  have hBridge2 : q11EdgeS001G025082E2LogP5 = N3.frac (19447187968767005103271444903193149237544037590324727761245800434763023102797916683565726965741278985097922746948649) (498395756799996694644364829991120252173876334707351626362026651402283095637071534256391497189258187785072780599428024540201) := rfl
  have hBridge3 : q11EdgeS001G025082E2LogY = N3.frac (-337975859523) (1861047396029) := rfl
  have hInt4 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-337975859523 : Int) * (-337975859523 : Int) * (3463497410266321564968841 : Int) = (114227681620310629787529 : Int) * 1861047396029 * 1861047396029 := rfl
  have hBridge8 : (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) = N3.frac (114227681620310629787529) (3463497410266321564968841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082E2LogY ^ 2) = (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) := pow_two q11EdgeS001G025082E2LogY
  have hBridge10 : (q11EdgeS001G025082E2LogY ^ 2) = N3.frac (114227681620310629787529) (3463497410266321564968841) := hBridge9.trans hBridge8
  have hInt11 : (498395756799996694644364829991120252173876334707351626362026651402283095637071534256391497189258187785072780599428024540201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1726192412964511977834123458095718579348537872843653547502406918907664194873130649053804050504175796063134651366681581171348831209117157917916877041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19447187968767005103271444903193149237544037590324727761245800434763023102797916683565726965741278985097922746948649 : Int) * (114227681620310629787529 : Int) * (1726192412964511977834123458095718579348537872843653547502406918907664194873130649053804050504175796063134651366681581171348831209117157917916877041 : Int) = (2221407195706652838764180448722653640104417794518231687871224025954758733964498931821519981371383329294836883414931784961275294871943598321 : Int) * 498395756799996694644364829991120252173876334707351626362026651402283095637071534256391497189258187785072780599428024540201 * 3463497410266321564968841 := rfl
  have hBridge15 : (q11EdgeS001G025082E2LogP5 * (q11EdgeS001G025082E2LogY ^ 2)) = N3.frac (2221407195706652838764180448722653640104417794518231687871224025954758733964498931821519981371383329294836883414931784961275294871943598321) (1726192412964511977834123458095718579348537872843653547502406918907664194873130649053804050504175796063134651366681581171348831209117157917916877041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1726192412964511977834123458095718579348537872843653547502406918907664194873130649053804050504175796063134651366681581171348831209117157917916877041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1726192412964511977834123458095718579348537872843653547502406918907664194873130649053804050504175796063134651366681581171348831209117157917916877041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2221407195706652838764180448722653640104417794518231687871224025954758733964498931821519981371383329294836883414931784961275294871943598321 : Int) * 1726192412964511977834123458095718579348537872843653547502406918907664194873130649053804050504175796063134651366681581171348831209117157917916877041 = (2221407195706652838764180448722653640104417794518231687871224025954758733964498931821519981371383329294836883414931784961275294871943598321 : Int) * 1726192412964511977834123458095718579348537872843653547502406918907664194873130649053804050504175796063134651366681581171348831209117157917916877041 := rfl
  have hBridge19 : (q11EdgeS001G025082E2LogP5 * (q11EdgeS001G025082E2LogY ^ 2)) = q11EdgeS001G025082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082E2LogY ^ 2) 5 q11EdgeS001G025082E2LogP5 q11EdgeS001G025082E2LogP6 q11EdgeS001G025082E2LogP5_exact hBridge19
def q11EdgeS001G025082E2LogPositive : QI := ⟨((-1928080066417 : Rat) / 1099511627776), ((-241010008169 : Rat) / 137438953472)⟩
theorem q11EdgeS001G025082E2LogPositive_exact : logPos q11EdgeS001G025082E2LogArgument q11EdgeS001G025082E2LogK = q11EdgeS001G025082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G025082E2LogArgument q11EdgeS001G025082E2LogK q11EdgeS001G025082E2LogDown q11EdgeS001G025082E2LogUp q11EdgeS001G025082E2LogY q11EdgeS001G025082E2LogH0 q11EdgeS001G025082E2LogP6 q11EdgeS001G025082E2LogPositive
    q11EdgeS001G025082E2LogDown_exact q11EdgeS001G025082E2LogUp_exact q11EdgeS001G025082E2LogY_exact q11EdgeS001G025082E2LogH0_exact q11EdgeS001G025082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082E2LogDown = N3.frac (761535768253) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G025082E2LogUp = N3.frac (380767884127) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G025082E2LogY = N3.frac (-337975859523) (1861047396029) := rfl
  have hBridge7 : q11EdgeS001G025082E2LogH0 = N3.frac (194034573279191614526136494894514792561791872266965515623487755620768610269847910265061180172946212722710392295230922666380012) (191882366367998727438080459546581297086942388862330376149380260789878991820272540688710726417864402297253020530779789447977385) := rfl
  have hBridge8 : q11EdgeS001G025082E2LogP6 = N3.frac (2221407195706652838764180448722653640104417794518231687871224025954758733964498931821519981371383329294836883414931784961275294871943598321) (1726192412964511977834123458095718579348537872843653547502406918907664194873130649053804050504175796063134651366681581171348831209117157917916877041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (761535768253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 761535768252 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G025082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1861047396029 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1861047396028 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-337975859523 : Int) * 1 < (0 : Int) * 1861047396029 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337975859522 rfl
  have hBridge16 : q11EdgeS001G025082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G025082E2LogY) = N3.frac (337975859523) (1861047396029) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-337975859523) (1861047396029))
  have hInt18 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (191882366367998727438080459546581297086942388862330376149380260789878991820272540688710726417864402297253020530779789447977385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (357102178273046598054625353573352796972807376009780678301512222265137228445130002621817047677207564842517219478562602596979203715130804165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-337975859523 : Int) * (194034573279191614526136494894514792561791872266965515623487755620768610269847910265061180172946212722710392295230922666380012 : Int) * (357102178273046598054625353573352796972807376009780678301512222265137228445130002621817047677207564842517219478562602596979203715130804165 : Int) = (-65579001681213314570085074210392138234109655118463096661849159452995445485850052442319427125132262036205642898185187861938127530647054276 : Int) * 1861047396029 * 191882366367998727438080459546581297086942388862330376149380260789878991820272540688710726417864402297253020530779789447977385 := rfl
  have hBridge22 : (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogH0) = N3.frac (-65579001681213314570085074210392138234109655118463096661849159452995445485850052442319427125132262036205642898185187861938127530647054276) (357102178273046598054625353573352796972807376009780678301512222265137228445130002621817047677207564842517219478562602596979203715130804165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (357102178273046598054625353573352796972807376009780678301512222265137228445130002621817047677207564842517219478562602596979203715130804165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (357102178273046598054625353573352796972807376009780678301512222265137228445130002621817047677207564842517219478562602596979203715130804165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-65579001681213314570085074210392138234109655118463096661849159452995445485850052442319427125132262036205642898185187861938127530647054276 : Int) * (357102178273046598054625353573352796972807376009780678301512222265137228445130002621817047677207564842517219478562602596979203715130804165 : Int) = (-131158003362426629140170148420784276468219310236926193323698318905990890971700104884638854250264524072411285796370375723876255061294108552 : Int) * 1 * 357102178273046598054625353573352796972807376009780678301512222265137228445130002621817047677207564842517219478562602596979203715130804165 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogH0)) = N3.frac (-131158003362426629140170148420784276468219310236926193323698318905990890971700104884638854250264524072411285796370375723876255061294108552) (357102178273046598054625353573352796972807376009780678301512222265137228445130002621817047677207564842517219478562602596979203715130804165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1726192412964511977834123458095718579348537872843653547502406918907664194873130649053804050504175796063134651366681581171348831209117157917916877041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3212525895192621236734976028988741761130191623464168148017982653043061414959398606440692680907609169854144892609161502689735137983340134307124383341224824670189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (337975859523 : Int) * (2221407195706652838764180448722653640104417794518231687871224025954758733964498931821519981371383329294836883414931784961275294871943598321 : Int) * (3212525895192621236734976028988741761130191623464168148017982653043061414959398606440692680907609169854144892609161502689735137983340134307124383341224824670189 : Int) = (750782006319533068550691820261710691455715307571795352402331994310148043823742819850393591732312228993935841158244113474699623054570411860117434660883 : Int) * 1861047396029 * 1726192412964511977834123458095718579348537872843653547502406918907664194873130649053804050504175796063134651366681581171348831209117157917916877041 := rfl
  have hBridge32 : ((-q11EdgeS001G025082E2LogY) * q11EdgeS001G025082E2LogP6) = N3.frac (750782006319533068550691820261710691455715307571795352402331994310148043823742819850393591732312228993935841158244113474699623054570411860117434660883) (3212525895192621236734976028988741761130191623464168148017982653043061414959398606440692680907609169854144892609161502689735137983340134307124383341224824670189) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1861047396029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-337975859523 : Int) * (-337975859523 : Int) * (3463497410266321564968841 : Int) = (114227681620310629787529 : Int) * 1861047396029 * 1861047396029 := rfl
  have hBridge37 : (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) = N3.frac (114227681620310629787529) (3463497410266321564968841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G025082E2LogY ^ 2) = (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogY) := pow_two q11EdgeS001G025082E2LogY
  have hBridge39 : (q11EdgeS001G025082E2LogY ^ 2) = N3.frac (114227681620310629787529) (3463497410266321564968841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3463497410266321564968841 - (114227681620310629787529 : Int) * 1) * (3463497410266321564968841 : Int) = (3349269728646010935181312 : Int) * 1 * 3463497410266321564968841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G025082E2LogY ^ 2)) = N3.frac (3349269728646010935181312) (3463497410266321564968841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3212525895192621236734976028988741761130191623464168148017982653043061414959398606440692680907609169854144892609161502689735137983340134307124383341224824670189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3463497410266321564968841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3106575365515496626855051468465993456852626616127356006831870074670678405092798258961807949334337417932206078492777154640596240795942452259120610259561923739648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3349269728646010935181312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (750782006319533068550691820261710691455715307571795352402331994310148043823742819850393591732312228993935841158244113474699623054570411860117434660883 : Int) * 3463497410266321564968841 * (3106575365515496626855051468465993456852626616127356006831870074670678405092798258961807949334337417932206078492777154640596240795942452259120610259561923739648 : Int) = (750782006319533068550691820261710691455715307571795352402331994310148043823742819850393591732312228993935841158244113474699623054570411860117434660883 : Int) * 3212525895192621236734976028988741761130191623464168148017982653043061414959398606440692680907609169854144892609161502689735137983340134307124383341224824670189 * (3349269728646010935181312 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G025082E2LogY) * q11EdgeS001G025082E2LogP6) / ((1 : Rat) - (q11EdgeS001G025082E2LogY ^ 2))) = N3.frac (750782006319533068550691820261710691455715307571795352402331994310148043823742819850393591732312228993935841158244113474699623054570411860117434660883) (3106575365515496626855051468465993456852626616127356006831870074670678405092798258961807949334337417932206078492777154640596240795942452259120610259561923739648) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3106575365515496626855051468465993456852626616127356006831870074670678405092798258961807949334337417932206078492777154640596240795942452259120610259561923739648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1553287682757748313427525734232996728426313308063678003415935037335339202546399129480903974667168708966103039246388577320298120397971226129560305129780961869824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (750782006319533068550691820261710691455715307571795352402331994310148043823742819850393591732312228993935841158244113474699623054570411860117434660883 : Int) * (1553287682757748313427525734232996728426313308063678003415935037335339202546399129480903974667168708966103039246388577320298120397971226129560305129780961869824 : Int) = (750782006319533068550691820261710691455715307571795352402331994310148043823742819850393591732312228993935841158244113474699623054570411860117434660883 : Int) * 1 * 3106575365515496626855051468465993456852626616127356006831870074670678405092798258961807949334337417932206078492777154640596240795942452259120610259561923739648 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G025082E2LogY) * q11EdgeS001G025082E2LogP6) / ((1 : Rat) - (q11EdgeS001G025082E2LogY ^ 2)))) = N3.frac (750782006319533068550691820261710691455715307571795352402331994310148043823742819850393591732312228993935841158244113474699623054570411860117434660883) (1553287682757748313427525734232996728426313308063678003415935037335339202546399129480903974667168708966103039246388577320298120397971226129560305129780961869824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G025082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G025082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G025082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G025082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((380767884127 : Int) * 1099511627776 - (761535768253 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G025082E2LogUp - q11EdgeS001G025082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (761535768253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (761535768253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (761535768253 : Int) = (1 : Int) * 1099511627776 * (761535768253 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G025082E2LogUp - q11EdgeS001G025082E2LogDown) / q11EdgeS001G025082E2LogDown) = N3.frac (1) (761535768253) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (357102178273046598054625353573352796972807376009780678301512222265137228445130002621817047677207564842517219478562602596979203715130804165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1553287682757748313427525734232996728426313308063678003415935037335339202546399129480903974667168708966103039246388577320298120397971226129560305129780961869824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (598015757861733100669597407679703740444130623604516031315134989374105592980363664850148030246859952951949670109859602268314776353218922059880717474965670319882240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-131158003362426629140170148420784276468219310236926193323698318905990890971700104884638854250264524072411285796370375723876255061294108552 : Int) * 1553287682757748313427525734232996728426313308063678003415935037335339202546399129480903974667168708966103039246388577320298120397971226129560305129780961869824 - (750782006319533068550691820261710691455715307571795352402331994310148043823742819850393591732312228993935841158244113474699623054570411860117434660883 : Int) * 357102178273046598054625353573352796972807376009780678301512222265137228445130002621817047677207564842517219478562602596979203715130804165) * (598015757861733100669597407679703740444130623604516031315134989374105592980363664850148030246859952951949670109859602268314776353218922059880717474965670319882240 : Int) = (-219641765454764685437484950062210172708984538043740143512919223559415837606185700952210940878901337445160282471921326605147638174155979474835635960816399109330067 : Int) * 357102178273046598054625353573352796972807376009780678301512222265137228445130002621817047677207564842517219478562602596979203715130804165 * 1553287682757748313427525734232996728426313308063678003415935037335339202546399129480903974667168708966103039246388577320298120397971226129560305129780961869824 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082E2LogY) * q11EdgeS001G025082E2LogP6) / ((1 : Rat) - (q11EdgeS001G025082E2LogY ^ 2))))) = N3.frac (-219641765454764685437484950062210172708984538043740143512919223559415837606185700952210940878901337445160282471921326605147638174155979474835635960816399109330067) (598015757861733100669597407679703740444130623604516031315134989374105592980363664850148030246859952951949670109859602268314776353218922059880717474965670319882240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G025082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (598015757861733100669597407679703740444130623604516031315134989374105592980363664850148030246859952951949670109859602268314776353218922059880717474965670319882240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (57031226907895383898696652191133855862057745323611834651483057916079100893055311665549090408979411406702963839517555453139760623285190778720924136635367424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-219641765454764685437484950062210172708984538043740143512919223559415837606185700952210940878901337445160282471921326605147638174155979474835635960816399109330067 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 598015757861733100669597407679703740444130623604516031315134989374105592980363664850148030246859952951949670109859602268314776353218922059880717474965670319882240) * (57031226907895383898696652191133855862057745323611834651483057916079100893055311665549090408979411406702963839517555453139760623285190778720924136635367424000000000000000000000 : Int) = (-100008739322597806917811953929094761029719497433956618672099522514456522882686885559052429447230708764236059160830024209367021696722469632795060617002431641462821583610046370339 : Int) * 598015757861733100669597407679703740444130623604516031315134989374105592980363664850148030246859952951949670109859602268314776353218922059880717474965670319882240 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082E2LogY) * q11EdgeS001G025082E2LogP6) / ((1 : Rat) - (q11EdgeS001G025082E2LogY ^ 2))))) + ((q11EdgeS001G025082E2LogK : Rat) * L2.hi)) = N3.frac (-100008739322597806917811953929094761029719497433956618672099522514456522882686885559052429447230708764236059160830024209367021696722469632795060617002431641462821583610046370339) (57031226907895383898696652191133855862057745323611834651483057916079100893055311665549090408979411406702963839517555453139760623285190778720924136635367424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (357102178273046598054625353573352796972807376009780678301512222265137228445130002621817047677207564842517219478562602596979203715130804165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1553287682757748313427525734232996728426313308063678003415935037335339202546399129480903974667168708966103039246388577320298120397971226129560305129780961869824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (598015757861733100669597407679703740444130623604516031315134989374105592980363664850148030246859952951949670109859602268314776353218922059880717474965670319882240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-131158003362426629140170148420784276468219310236926193323698318905990890971700104884638854250264524072411285796370375723876255061294108552 : Int) * 1553287682757748313427525734232996728426313308063678003415935037335339202546399129480903974667168708966103039246388577320298120397971226129560305129780961869824 + (750782006319533068550691820261710691455715307571795352402331994310148043823742819850393591732312228993935841158244113474699623054570411860117434660883 : Int) * 357102178273046598054625353573352796972807376009780678301512222265137228445130002621817047677207564842517219478562602596979203715130804165) * (598015757861733100669597407679703740444130623604516031315134989374105592980363664850148030246859952951949670109859602268314776353218922059880717474965670319882240 : Int) = (-219641764876662540571444487278177471107467305622839356682636802209620201987371707207928969594098271811279866146590728913299670798637269722816418828525974420450157 : Int) * 357102178273046598054625353573352796972807376009780678301512222265137228445130002621817047677207564842517219478562602596979203715130804165 * 1553287682757748313427525734232996728426313308063678003415935037335339202546399129480903974667168708966103039246388577320298120397971226129560305129780961869824 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082E2LogY) * q11EdgeS001G025082E2LogP6) / ((1 : Rat) - (q11EdgeS001G025082E2LogY ^ 2))))) = N3.frac (-219641764876662540571444487278177471107467305622839356682636802209620201987371707207928969594098271811279866146590728913299670798637269722816418828525974420450157) (598015757861733100669597407679703740444130623604516031315134989374105592980363664850148030246859952951949670109859602268314776353218922059880717474965670319882240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (598015757861733100669597407679703740444130623604516031315134989374105592980363664850148030246859952951949670109859602268314776353218922059880717474965670319882240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (761535768253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (598015757861733100669597407679703740444130623604516031315134989374105592980363664850148030246859952951949670109859602268314776353218922059880717474965670319882240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-219641764876662540571444487278177471107467305622839356682636802209620201987371707207928969594098271811279866146590728913299670798637269722816418828525974420450157 : Int) * 761535768253 + (1 : Int) * 598015757861733100669597407679703740444130623604516031315134989374105592980363664850148030246859952951949670109859602268314776353218922059880717474965670319882240) * (598015757861733100669597407679703740444130623604516031315134989374105592980363664850148030246859952951949670109859602268314776353218922059880717474965670319882240 : Int) = (-219641764875877264576813781666949990472520752278804368916226775719028103774521506920121525476732973391634999967722294559135303156401022504461931274349536359476077 : Int) * 598015757861733100669597407679703740444130623604516031315134989374105592980363664850148030246859952951949670109859602268314776353218922059880717474965670319882240 * 761535768253 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082E2LogY) * q11EdgeS001G025082E2LogP6) / ((1 : Rat) - (q11EdgeS001G025082E2LogY ^ 2))))) + ((q11EdgeS001G025082E2LogUp - q11EdgeS001G025082E2LogDown) / q11EdgeS001G025082E2LogDown)) = N3.frac (-219641764875877264576813781666949990472520752278804368916226775719028103774521506920121525476732973391634999967722294559135303156401022504461931274349536359476077) (598015757861733100669597407679703740444130623604516031315134989374105592980363664850148030246859952951949670109859602268314776353218922059880717474965670319882240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G025082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (598015757861733100669597407679703740444130623604516031315134989374105592980363664850148030246859952951949670109859602268314776353218922059880717474965670319882240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (57031226907895383898696652191133855862057745323611834651483057916079100893055311665549090408979411406702963839517555453139760623285190778720924136635367424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-219641764875877264576813781666949990472520752278804368916226775719028103774521506920121525476732973391634999967722294559135303156401022504461931274349536359476077 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 598015757861733100669597407679703740444130623604516031315134989374105592980363664850148030246859952951949670109859602268314776353218922059880717474965670319882240) * (57031226907895383898696652191133855862057745323611834651483057916079100893055311665549090408979411406702963839517555453139760623285190778720924136635367424000000000000000000000 : Int) = (-100008739267390800381150119220787146852225164111403443501431806575163923596197926817784497834440687689633400072247722883386240679612152767359428460709201528054375134811873291741 : Int) * 598015757861733100669597407679703740444130623604516031315134989374105592980363664850148030246859952951949670109859602268314776353218922059880717474965670319882240 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082E2LogY) * q11EdgeS001G025082E2LogP6) / ((1 : Rat) - (q11EdgeS001G025082E2LogY ^ 2))))) + ((q11EdgeS001G025082E2LogUp - q11EdgeS001G025082E2LogDown) / q11EdgeS001G025082E2LogDown)) + ((q11EdgeS001G025082E2LogK : Rat) * L2.lo)) = N3.frac (-100008739267390800381150119220787146852225164111403443501431806575163923596197926817784497834440687689633400072247722883386240679612152767359428460709201528054375134811873291741) (57031226907895383898696652191133855862057745323611834651483057916079100893055311665549090408979411406702963839517555453139760623285190778720924136635367424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (57031226907895383898696652191133855862057745323611834651483057916079100893055311665549090408979411406702963839517555453139760623285190778720924136635367424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1928080066417 : Int) * 57031226907895383898696652191133855862057745323611834651483057916079100893055311665549090408979411406702963839517555453139760623285190778720924136635367424000000000000000000000 ≤ (-100008739322597806917811953929094761029719497433956618672099522514456522882686885559052429447230708764236059160830024209367021696722469632795060617002431641462821583610046370339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2755063915578643566813803112987857544480460829614759041598495383679900604960652866928749442039097648101149632568741350759963299529268058603089922163626627051832921725585063936 rfl
  have hInt115 : (-100008739322597806917811953929094761029719497433956618672099522514456522882686885559052429447230708764236059160830024209367021696722469632795060617002431641462821583610046370339 : Int) * 1099511627776 < ((-1928080066417 : Int)+1) * 57031226907895383898696652191133855862057745323611834651483057916079100893055311665549090408979411406702963839517555453139760623285190778720924136635367424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54276162992316740331882849078145998317577284493997075609884562532399200288094658798620340966940313758601814206948814102379797323755922720117834214471740796948167078274414936063 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082E2LogY) * q11EdgeS001G025082E2LogP6) / ((1 : Rat) - (q11EdgeS001G025082E2LogY ^ 2))))) + ((q11EdgeS001G025082E2LogK : Rat) * L2.hi))) = N3.frac (-1928080066417) 1099511627776 := root129_rdn_cert (-1928080066417 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (57031226907895383898696652191133855862057745323611834651483057916079100893055311665549090408979411406702963839517555453139760623285190778720924136635367424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1928080065352 : Int)-1) * 57031226907895383898696652191133855862057745323611834651483057916079100893055311665549090408979411406702963839517555453139760623285190778720924136635367424000000000000000000000 < (-100008739267390800381150119220787146852225164111403443501431806575163923596197926817784497834440687689633400072247722883386240679612152767359428460709201528054375134811873291741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22275255680216276739534886178335036811399520724749651087211512113087739856916554450101566913659787821274331459141475024820064602364143017078092904794725956457753465993753001983 rfl
  have hInt119 : (-100008739267390800381150119220787146852225164111403443501431806575163923596197926817784497834440687689633400072247722883386240679612152767359428460709201528054375134811873291741 : Int) * 1099511627776 ≤ (-1928080065352 : Int) * 57031226907895383898696652191133855862057745323611834651483057916079100893055311665549090408979411406702963839517555453139760623285190778720924136635367424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34755971227679107159161766012798819050658224598862183564271545802991361036138757215447523495319623585428632380376080428319696020921047761642831231840641467542246534006246998016 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082E2LogY) * q11EdgeS001G025082E2LogP6) / ((1 : Rat) - (q11EdgeS001G025082E2LogY ^ 2))))) + ((q11EdgeS001G025082E2LogUp - q11EdgeS001G025082E2LogDown) / q11EdgeS001G025082E2LogDown)) + ((q11EdgeS001G025082E2LogK : Rat) * L2.lo))) = N3.frac (-1928080065352) 1099511627776 := root129_rup_cert (-1928080065352 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G025082E2LogPositive.lo = N3.frac (-1928080066417) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G025082E2LogPositive.hi = N3.frac (-241010008169) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1928080066417 : Int) * 1099511627776 = (-1928080066417 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082E2LogY) * q11EdgeS001G025082E2LogP6) / ((1 : Rat) - (q11EdgeS001G025082E2LogY ^ 2))))) + ((q11EdgeS001G025082E2LogK : Rat) * L2.hi))) = q11EdgeS001G025082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1928080065352 : Int) * 137438953472 = (-241010008169 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G025082E2LogY * q11EdgeS001G025082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082E2LogY) * q11EdgeS001G025082E2LogP6) / ((1 : Rat) - (q11EdgeS001G025082E2LogY ^ 2))))) + ((q11EdgeS001G025082E2LogUp - q11EdgeS001G025082E2LogDown) / q11EdgeS001G025082E2LogDown)) + ((q11EdgeS001G025082E2LogK : Rat) * L2.lo))) = q11EdgeS001G025082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G025082E2LogValue : QI := ⟨((-1928080066417 : Rat) / 1099511627776), ((-241010008169 : Rat) / 137438953472)⟩
theorem q11EdgeS001G025082E2LogValue_exact : logI q11EdgeS001G025082E2LogArgument = q11EdgeS001G025082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G025082E2LogArgument q11EdgeS001G025082E2LogK q11EdgeS001G025082E2LogPositive q11EdgeS001G025082E2LogValue q11EdgeS001G025082E2LogK_exact q11EdgeS001G025082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082E2LogArgument = N3.frac (271921545529372064552163915403062289126241) (1570410287297381224857460033634556025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570410287297381224857460033634556025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570410287297381224857460033634556024999999 rfl
  have hInt7 : (0 : Int) * 1570410287297381224857460033634556025000000 < (271921545529372064552163915403062289126241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271921545529372064552163915403062289126240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G025082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082E2LogPositive.lo = N3.frac (-1928080066417) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G025082E2LogPositive.hi = N3.frac (-241010008169) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G025082E2LogValue.lo = N3.frac (-1928080066417) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G025082E2LogValue.hi = N3.frac (-241010008169) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1928080066417 : Int) * 1099511627776 = (-1928080066417 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G025082E2LogPositive.lo = q11EdgeS001G025082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-241010008169 : Int) * 137438953472 = (-241010008169 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G025082E2LogPositive.hi = q11EdgeS001G025082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G025082E2AtanMagnitude : Rat := ((501205109170449921329 : Rat) / 143927009525000000000)
def q11EdgeS001G025082E2AtanReduced : Rat := ((143927009525000000000 : Rat) / 501205109170449921329)
def q11EdgeS001G025082E2AtanRatio : Rat := ((74502928929550078671 : Rat) / 2148747446206799685316)
def q11EdgeS001G025082E2AtanDown : Rat := ((9530766029 : Rat) / 274877906944)
def q11EdgeS001G025082E2AtanUp : Rat := ((38123064117 : Rat) / 1099511627776)
def q11EdgeS001G025082E2AtanIndex : Nat := 1
theorem q11EdgeS001G025082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G025082E2AtanArgument = q11EdgeS001G025082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G025082E2AtanArgument = N3.frac (501205109170449921329) (143927009525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt5 : (0 : Int) * 143927009525000000000 ≤ (501205109170449921329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 501205109170449921329 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G025082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G025082E2AtanMagnitude = N3.frac (501205109170449921329) (143927009525000000000) := rfl
  have hInt8 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (501205109170449921329 : Int) * 143927009525000000000 = (501205109170449921329 : Int) * 143927009525000000000 := rfl
  have hBridge11 : q11EdgeS001G025082E2AtanArgument = q11EdgeS001G025082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G025082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G025082E2AtanMagnitude = q11EdgeS001G025082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G025082E2AtanMagnitude = N3.frac (501205109170449921329) (143927009525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt5 : (1 : Int) * 143927009525000000000 < (501205109170449921329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 357278099645449921328 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G025082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (501205109170449921329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (501205109170449921329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 143927009525000000000 * (501205109170449921329 : Int) = (143927009525000000000 : Int) * 1 * (501205109170449921329 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G025082E2AtanMagnitude) = N3.frac (143927009525000000000) (501205109170449921329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G025082E2AtanReduced = N3.frac (143927009525000000000) (501205109170449921329) := rfl
  have hInt14 : (501205109170449921329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (501205109170449921329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (143927009525000000000 : Int) * 501205109170449921329 = (143927009525000000000 : Int) * 501205109170449921329 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G025082E2AtanMagnitude) = q11EdgeS001G025082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G025082E2AtanIndex_exact : atIdx q11EdgeS001G025082E2AtanReduced = q11EdgeS001G025082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G025082E2AtanReduced = N3.frac (143927009525000000000) (501205109170449921329) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (501205109170449921329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 501205109170449921328 rfl
  have hInt12 : (1 : Int) * 501205109170449921329 ≤ (143927009525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 650210967029550078671 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G025082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (501205109170449921329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 501205109170449921328 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (143927009525000000000 : Int) * 8 < (3 : Int) * 501205109170449921329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 352199251311349763986 rfl
  have hBridge25 : q11EdgeS001G025082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G025082E2AtanIndex]
theorem q11EdgeS001G025082E2AtanRatio_exact : (q11EdgeS001G025082E2AtanReduced - (q11EdgeS001G025082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G025082E2AtanReduced * ((q11EdgeS001G025082E2AtanIndex : Rat) / 4)) = q11EdgeS001G025082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G025082E2AtanReduced = N3.frac (143927009525000000000) (501205109170449921329) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G025082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G025082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G025082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G025082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (501205109170449921329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2004820436681799685316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((143927009525000000000 : Int) * 4 - (1 : Int) * 501205109170449921329) * (2004820436681799685316 : Int) = (74502928929550078671 : Int) * 501205109170449921329 * 4 := rfl
  have hBridge16 : (q11EdgeS001G025082E2AtanReduced - ((q11EdgeS001G025082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (74502928929550078671) (2004820436681799685316) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (501205109170449921329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (501205109170449921329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (143927009525000000000 : Int) * (1 : Int) * (501205109170449921329 : Int) = (35981752381250000000 : Int) * 501205109170449921329 * 4 := rfl
  have hBridge22 : (q11EdgeS001G025082E2AtanReduced * ((q11EdgeS001G025082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (35981752381250000000) (501205109170449921329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (501205109170449921329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (501205109170449921329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 501205109170449921329 + (35981752381250000000 : Int) * 1) * (501205109170449921329 : Int) = (537186861551699921329 : Int) * 1 * 501205109170449921329 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G025082E2AtanReduced * ((q11EdgeS001G025082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (537186861551699921329) (501205109170449921329) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2004820436681799685316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (501205109170449921329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2148747446206799685316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (537186861551699921329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (74502928929550078671 : Int) * 501205109170449921329 * (2148747446206799685316 : Int) = (74502928929550078671 : Int) * 2004820436681799685316 * (537186861551699921329 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082E2AtanReduced - ((q11EdgeS001G025082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082E2AtanReduced * ((q11EdgeS001G025082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (74502928929550078671) (2148747446206799685316) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G025082E2AtanRatio = N3.frac (74502928929550078671) (2148747446206799685316) := rfl
  have hInt35 : (2148747446206799685316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2148747446206799685316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (74502928929550078671 : Int) * 2148747446206799685316 = (74502928929550078671 : Int) * 2148747446206799685316 := rfl
  have hBridge38 : ((q11EdgeS001G025082E2AtanReduced - ((q11EdgeS001G025082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082E2AtanReduced * ((q11EdgeS001G025082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G025082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G025082E2AtanDown_exact : rdn q11EdgeS001G025082E2AtanRatio = q11EdgeS001G025082E2AtanDown := by
  have hBridge1 : q11EdgeS001G025082E2AtanRatio = N3.frac (74502928929550078671) (2148747446206799685316) := rfl
  have hInt2 : 0 < (2148747446206799685316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38123064116 : Int) * 2148747446206799685316 ≤ (74502928929550078671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 576162828389577045040 rfl
  have hInt4 : (74502928929550078671 : Int) * 1099511627776 < ((38123064116 : Int)+1) * 2148747446206799685316 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1572584617817222640275 rfl
  have hBridge5 : (rdn q11EdgeS001G025082E2AtanRatio) = N3.frac (38123064116) 1099511627776 := root129_rdn_cert (38123064116 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082E2AtanDown = N3.frac (9530766029) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38123064116 : Int) * 274877906944 = (9530766029 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G025082E2AtanRatio) = q11EdgeS001G025082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G025082E2AtanUp_exact : rup q11EdgeS001G025082E2AtanRatio = q11EdgeS001G025082E2AtanUp := by
  have hBridge1 : q11EdgeS001G025082E2AtanRatio = N3.frac (74502928929550078671) (2148747446206799685316) := rfl
  have hInt2 : 0 < (2148747446206799685316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38123064117 : Int)-1) * 2148747446206799685316 < (74502928929550078671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 576162828389577045039 rfl
  have hInt4 : (74502928929550078671 : Int) * 1099511627776 ≤ (38123064117 : Int) * 2148747446206799685316 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1572584617817222640276 rfl
  have hBridge5 : (rup q11EdgeS001G025082E2AtanRatio) = N3.frac (38123064117) 1099511627776 := root129_rup_cert (38123064117 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082E2AtanUp = N3.frac (38123064117) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38123064117 : Int) * 1099511627776 = (38123064117 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G025082E2AtanRatio) = q11EdgeS001G025082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G025082E2AtanH0 : Rat := ((8529579981109841219932029925703205633861125490075675154210725299098446631966280011014868797988513420581222480391929133 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G025082E2AtanH1 : Rat := ((37617294510146895647897389429812779010792280337859450621890324308662778772275414315006988432027 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G025082E2AtanH2 : Rat := ((298675431808065282504923067132811307362553185568370290701704439812096733 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G025082E2AtanH3 : Rat := ((564662129226276818526090106230683602723618663855 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G025082E2AtanH4 : Rat := ((830318981475161693750927 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G025082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082E2AtanP1 : Rat := ((90835501099540428841 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G025082E2AtanP2 : Rat := ((8251088260004610456962465655850184603281 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G025082E2AtanP3 : Rat := ((749491736714053916973823939567641905005577574640606195627321 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G025082E2AtanP4 : Rat := ((68080457474385910174632492523590719745971190138221735000130339487766071355964961 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G025082E2AtanP5 : Rat := ((6184122469771796750745577221170140852446832340453449396215816019731347645927977586743019581309840201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G025082E2AtanP6 : Rat := ((561737863402648716170495338395482693651932015785022638404175217573137698013854516295099858305326016474617463100721637041 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G025082E2AtanH6_exact : hsum (-q11EdgeS001G025082E2AtanDown ^ 2) 6 0 = q11EdgeS001G025082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G025082E2AtanDown = N3.frac (9530766029) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9530766029 : Int) * (9530766029 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90835501099540428841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E2AtanDown ^ 2) = (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) := pow_two q11EdgeS001G025082E2AtanDown
  have hBridge8 : (q11EdgeS001G025082E2AtanDown ^ 2) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082E2AtanDown ^ 2)) = N3.frac (-90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G025082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G025082E2AtanH5_exact : hsum (-q11EdgeS001G025082E2AtanDown ^ 2) 5 1 = q11EdgeS001G025082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G025082E2AtanDown = N3.frac (9530766029) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9530766029 : Int) * (9530766029 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90835501099540428841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E2AtanDown ^ 2) = (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) := pow_two q11EdgeS001G025082E2AtanDown
  have hBridge8 : (q11EdgeS001G025082E2AtanDown ^ 2) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082E2AtanDown ^ 2)) = N3.frac (-90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-90835501099540428841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082E2AtanDown ^ 2)) * q11EdgeS001G025082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082E2AtanDown ^ 2)) * q11EdgeS001G025082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082E2AtanDown ^ 2)) * q11EdgeS001G025082E2AtanH6)) = q11EdgeS001G025082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082E2AtanDown ^ 2) 5 0 q11EdgeS001G025082E2AtanH6 q11EdgeS001G025082E2AtanH5 q11EdgeS001G025082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_36ffc1a0d00e9e25 : q11EdgeS001G025082E2AtanH4 = N3.frac (830318981475161693750927) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G025082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E2AtanH4_exact : hsum (-q11EdgeS001G025082E2AtanDown ^ 2) 4 2 = q11EdgeS001G025082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G025082E2AtanDown = N3.frac (9530766029) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9530766029 : Int) * (9530766029 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90835501099540428841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E2AtanDown ^ 2) = (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) := pow_two q11EdgeS001G025082E2AtanDown
  have hBridge8 : (q11EdgeS001G025082E2AtanDown ^ 2) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082E2AtanDown ^ 2)) = N3.frac (-90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082E2AtanH4 = N3.frac (830318981475161693750927) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_36ffc1a0d00e9e25
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-90835501099540428841 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-90835501099540428841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082E2AtanDown ^ 2)) * q11EdgeS001G025082E2AtanH5) = N3.frac (-90835501099540428841) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-90835501099540428841 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830318981475161693750927 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082E2AtanDown ^ 2)) * q11EdgeS001G025082E2AtanH5)) = N3.frac (830318981475161693750927) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830318981475161693750927 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830318981475161693750927 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082E2AtanDown ^ 2)) * q11EdgeS001G025082E2AtanH5)) = q11EdgeS001G025082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082E2AtanDown ^ 2) 4 1 q11EdgeS001G025082E2AtanH5 q11EdgeS001G025082E2AtanH4 q11EdgeS001G025082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_93a95701f88a7496 : q11EdgeS001G025082E2AtanH3 = N3.frac (564662129226276818526090106230683602723618663855) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G025082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E2AtanH3_exact : hsum (-q11EdgeS001G025082E2AtanDown ^ 2) 3 3 = q11EdgeS001G025082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G025082E2AtanDown = N3.frac (9530766029) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9530766029 : Int) * (9530766029 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90835501099540428841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E2AtanDown ^ 2) = (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) := pow_two q11EdgeS001G025082E2AtanDown
  have hBridge8 : (q11EdgeS001G025082E2AtanDown ^ 2) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082E2AtanDown ^ 2)) = N3.frac (-90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082E2AtanH3 = N3.frac (564662129226276818526090106230683602723618663855) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_93a95701f88a7496
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082E2AtanH4 = N3.frac (830318981475161693750927) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_36ffc1a0d00e9e25
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-90835501099540428841 : Int) * (830318981475161693750927 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-75422440754756338998733953045210183421285607 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082E2AtanDown ^ 2)) * q11EdgeS001G025082E2AtanH4) = N3.frac (-75422440754756338998733953045210183421285607) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-75422440754756338998733953045210183421285607 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564662129226276818526090106230683602723618663855 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082E2AtanDown ^ 2)) * q11EdgeS001G025082E2AtanH4)) = N3.frac (564662129226276818526090106230683602723618663855) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564662129226276818526090106230683602723618663855 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564662129226276818526090106230683602723618663855 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082E2AtanDown ^ 2)) * q11EdgeS001G025082E2AtanH4)) = q11EdgeS001G025082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082E2AtanDown ^ 2) 3 2 q11EdgeS001G025082E2AtanH4 q11EdgeS001G025082E2AtanH3 q11EdgeS001G025082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_162032c003f96da5 : q11EdgeS001G025082E2AtanH2 = N3.frac (298675431808065282504923067132811307362553185568370290701704439812096733) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G025082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E2AtanH2_exact : hsum (-q11EdgeS001G025082E2AtanDown ^ 2) 2 4 = q11EdgeS001G025082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G025082E2AtanDown = N3.frac (9530766029) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9530766029 : Int) * (9530766029 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90835501099540428841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E2AtanDown ^ 2) = (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) := pow_two q11EdgeS001G025082E2AtanDown
  have hBridge8 : (q11EdgeS001G025082E2AtanDown ^ 2) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082E2AtanDown ^ 2)) = N3.frac (-90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082E2AtanH2 = N3.frac (298675431808065282504923067132811307362553185568370290701704439812096733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_162032c003f96da5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082E2AtanH3 = N3.frac (564662129226276818526090106230683602723618663855) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_93a95701f88a7496
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-90835501099540428841 : Int) * (564662129226276818526090106230683602723618663855 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-51291367460202307668959230412471509347094357751915393754478126242055 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082E2AtanDown ^ 2)) * q11EdgeS001G025082E2AtanH3) = N3.frac (-51291367460202307668959230412471509347094357751915393754478126242055) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-51291367460202307668959230412471509347094357751915393754478126242055 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298675431808065282504923067132811307362553185568370290701704439812096733 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082E2AtanDown ^ 2)) * q11EdgeS001G025082E2AtanH3)) = N3.frac (298675431808065282504923067132811307362553185568370290701704439812096733) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298675431808065282504923067132811307362553185568370290701704439812096733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298675431808065282504923067132811307362553185568370290701704439812096733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082E2AtanDown ^ 2)) * q11EdgeS001G025082E2AtanH3)) = q11EdgeS001G025082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082E2AtanDown ^ 2) 2 3 q11EdgeS001G025082E2AtanH3 q11EdgeS001G025082E2AtanH2 q11EdgeS001G025082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b589ffb55f5f124b : q11EdgeS001G025082E2AtanH1 = N3.frac (37617294510146895647897389429812779010792280337859450621890324308662778772275414315006988432027) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G025082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E2AtanH1_exact : hsum (-q11EdgeS001G025082E2AtanDown ^ 2) 1 5 = q11EdgeS001G025082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G025082E2AtanDown = N3.frac (9530766029) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9530766029 : Int) * (9530766029 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90835501099540428841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E2AtanDown ^ 2) = (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) := pow_two q11EdgeS001G025082E2AtanDown
  have hBridge8 : (q11EdgeS001G025082E2AtanDown ^ 2) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082E2AtanDown ^ 2)) = N3.frac (-90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082E2AtanH1 = N3.frac (37617294510146895647897389429812779010792280337859450621890324308662778772275414315006988432027) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b589ffb55f5f124b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082E2AtanH2 = N3.frac (298675431808065282504923067132811307362553185568370290701704439812096733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_162032c003f96da5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-90835501099540428841 : Int) * (298675431808065282504923067132811307362553185568370290701704439812096733 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-27130332514407226343486891992529405438855577087051289865551195406187647351048015262195076453 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082E2AtanDown ^ 2)) * q11EdgeS001G025082E2AtanH2) = N3.frac (-27130332514407226343486891992529405438855577087051289865551195406187647351048015262195076453) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-27130332514407226343486891992529405438855577087051289865551195406187647351048015262195076453 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37617294510146895647897389429812779010792280337859450621890324308662778772275414315006988432027 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082E2AtanDown ^ 2)) * q11EdgeS001G025082E2AtanH2)) = N3.frac (37617294510146895647897389429812779010792280337859450621890324308662778772275414315006988432027) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37617294510146895647897389429812779010792280337859450621890324308662778772275414315006988432027 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37617294510146895647897389429812779010792280337859450621890324308662778772275414315006988432027 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082E2AtanDown ^ 2)) * q11EdgeS001G025082E2AtanH2)) = q11EdgeS001G025082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082E2AtanDown ^ 2) 1 4 q11EdgeS001G025082E2AtanH2 q11EdgeS001G025082E2AtanH1 q11EdgeS001G025082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a8c4a2e5fba947c3 : q11EdgeS001G025082E2AtanH0 = N3.frac (8529579981109841219932029925703205633861125490075675154210725299098446631966280011014868797988513420581222480391929133) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G025082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E2AtanH0_exact : hsum (-q11EdgeS001G025082E2AtanDown ^ 2) 0 6 = q11EdgeS001G025082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G025082E2AtanDown = N3.frac (9530766029) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9530766029 : Int) * (9530766029 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90835501099540428841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E2AtanDown ^ 2) = (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) := pow_two q11EdgeS001G025082E2AtanDown
  have hBridge8 : (q11EdgeS001G025082E2AtanDown ^ 2) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082E2AtanDown ^ 2)) = N3.frac (-90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082E2AtanH0 = N3.frac (8529579981109841219932029925703205633861125490075675154210725299098446631966280011014868797988513420581222480391929133) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a8c4a2e5fba947c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082E2AtanH1 = N3.frac (37617294510146895647897389429812779010792280337859450621890324308662778772275414315006988432027) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b589ffb55f5f124b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-90835501099540428841 : Int) * (37617294510146895647897389429812779010792280337859450621890324308662778772275414315006988432027 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-3416985796838184477149695984145730801455545684498139816826991258517489173584662019533237835001122880962893758890707 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082E2AtanDown ^ 2)) * q11EdgeS001G025082E2AtanH1) = N3.frac (-3416985796838184477149695984145730801455545684498139816826991258517489173584662019533237835001122880962893758890707) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-3416985796838184477149695984145730801455545684498139816826991258517489173584662019533237835001122880962893758890707 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8529579981109841219932029925703205633861125490075675154210725299098446631966280011014868797988513420581222480391929133 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082E2AtanDown ^ 2)) * q11EdgeS001G025082E2AtanH1)) = N3.frac (8529579981109841219932029925703205633861125490075675154210725299098446631966280011014868797988513420581222480391929133) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8529579981109841219932029925703205633861125490075675154210725299098446631966280011014868797988513420581222480391929133 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8529579981109841219932029925703205633861125490075675154210725299098446631966280011014868797988513420581222480391929133 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082E2AtanDown ^ 2)) * q11EdgeS001G025082E2AtanH1)) = q11EdgeS001G025082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082E2AtanDown ^ 2) 0 5 q11EdgeS001G025082E2AtanH1 q11EdgeS001G025082E2AtanH0 q11EdgeS001G025082E2AtanH1_exact hBridge33
theorem q11EdgeS001G025082E2AtanP0_exact : (q11EdgeS001G025082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G025082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G025082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_16f3046376b01afb : q11EdgeS001G025082E2AtanP1 = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G025082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E2AtanP1_exact : (q11EdgeS001G025082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G025082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G025082E2AtanP1 = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_16f3046376b01afb
  have hBridge2 : q11EdgeS001G025082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082E2AtanDown = N3.frac (9530766029) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9530766029 : Int) * (9530766029 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90835501099540428841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082E2AtanDown ^ 2) = (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) := pow_two q11EdgeS001G025082E2AtanDown
  have hBridge10 : (q11EdgeS001G025082E2AtanDown ^ 2) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (90835501099540428841 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90835501099540428841 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082E2AtanP0 * (q11EdgeS001G025082E2AtanDown ^ 2)) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90835501099540428841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (90835501099540428841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082E2AtanP0 * (q11EdgeS001G025082E2AtanDown ^ 2)) = q11EdgeS001G025082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082E2AtanDown ^ 2) 0 q11EdgeS001G025082E2AtanP0 q11EdgeS001G025082E2AtanP1 q11EdgeS001G025082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_806dcf40ec838dbd : q11EdgeS001G025082E2AtanP2 = N3.frac (8251088260004610456962465655850184603281) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G025082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E2AtanP2_exact : (q11EdgeS001G025082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G025082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G025082E2AtanP2 = N3.frac (8251088260004610456962465655850184603281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_806dcf40ec838dbd
  have hBridge2 : q11EdgeS001G025082E2AtanP1 = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_16f3046376b01afb
  have hBridge3 : q11EdgeS001G025082E2AtanDown = N3.frac (9530766029) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9530766029 : Int) * (9530766029 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90835501099540428841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082E2AtanDown ^ 2) = (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) := pow_two q11EdgeS001G025082E2AtanDown
  have hBridge10 : (q11EdgeS001G025082E2AtanDown ^ 2) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90835501099540428841 : Int) * (90835501099540428841 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (8251088260004610456962465655850184603281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082E2AtanP1 * (q11EdgeS001G025082E2AtanDown ^ 2)) = N3.frac (8251088260004610456962465655850184603281) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8251088260004610456962465655850184603281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (8251088260004610456962465655850184603281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082E2AtanP1 * (q11EdgeS001G025082E2AtanDown ^ 2)) = q11EdgeS001G025082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082E2AtanDown ^ 2) 1 q11EdgeS001G025082E2AtanP1 q11EdgeS001G025082E2AtanP2 q11EdgeS001G025082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_085d9c591c836e4c : q11EdgeS001G025082E2AtanP3 = N3.frac (749491736714053916973823939567641905005577574640606195627321) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G025082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E2AtanP3_exact : (q11EdgeS001G025082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G025082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G025082E2AtanP3 = N3.frac (749491736714053916973823939567641905005577574640606195627321) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_085d9c591c836e4c
  have hBridge2 : q11EdgeS001G025082E2AtanP2 = N3.frac (8251088260004610456962465655850184603281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_806dcf40ec838dbd
  have hBridge3 : q11EdgeS001G025082E2AtanDown = N3.frac (9530766029) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9530766029 : Int) * (9530766029 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90835501099540428841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082E2AtanDown ^ 2) = (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) := pow_two q11EdgeS001G025082E2AtanDown
  have hBridge10 : (q11EdgeS001G025082E2AtanDown ^ 2) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8251088260004610456962465655850184603281 : Int) * (90835501099540428841 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (749491736714053916973823939567641905005577574640606195627321 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082E2AtanP2 * (q11EdgeS001G025082E2AtanDown ^ 2)) = N3.frac (749491736714053916973823939567641905005577574640606195627321) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (749491736714053916973823939567641905005577574640606195627321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (749491736714053916973823939567641905005577574640606195627321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082E2AtanP2 * (q11EdgeS001G025082E2AtanDown ^ 2)) = q11EdgeS001G025082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082E2AtanDown ^ 2) 2 q11EdgeS001G025082E2AtanP2 q11EdgeS001G025082E2AtanP3 q11EdgeS001G025082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7bb1ba6975ef2bee : q11EdgeS001G025082E2AtanP4 = N3.frac (68080457474385910174632492523590719745971190138221735000130339487766071355964961) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G025082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E2AtanP4_exact : (q11EdgeS001G025082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G025082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G025082E2AtanP4 = N3.frac (68080457474385910174632492523590719745971190138221735000130339487766071355964961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7bb1ba6975ef2bee
  have hBridge2 : q11EdgeS001G025082E2AtanP3 = N3.frac (749491736714053916973823939567641905005577574640606195627321) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_085d9c591c836e4c
  have hBridge3 : q11EdgeS001G025082E2AtanDown = N3.frac (9530766029) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9530766029 : Int) * (9530766029 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90835501099540428841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082E2AtanDown ^ 2) = (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) := pow_two q11EdgeS001G025082E2AtanDown
  have hBridge10 : (q11EdgeS001G025082E2AtanDown ^ 2) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (749491736714053916973823939567641905005577574640606195627321 : Int) * (90835501099540428841 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (68080457474385910174632492523590719745971190138221735000130339487766071355964961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082E2AtanP3 * (q11EdgeS001G025082E2AtanDown ^ 2)) = N3.frac (68080457474385910174632492523590719745971190138221735000130339487766071355964961) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68080457474385910174632492523590719745971190138221735000130339487766071355964961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (68080457474385910174632492523590719745971190138221735000130339487766071355964961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082E2AtanP3 * (q11EdgeS001G025082E2AtanDown ^ 2)) = q11EdgeS001G025082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082E2AtanDown ^ 2) 3 q11EdgeS001G025082E2AtanP3 q11EdgeS001G025082E2AtanP4 q11EdgeS001G025082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_13bd89d1d19ef2eb : q11EdgeS001G025082E2AtanP5 = N3.frac (6184122469771796750745577221170140852446832340453449396215816019731347645927977586743019581309840201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G025082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E2AtanP5_exact : (q11EdgeS001G025082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G025082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G025082E2AtanP5 = N3.frac (6184122469771796750745577221170140852446832340453449396215816019731347645927977586743019581309840201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_13bd89d1d19ef2eb
  have hBridge2 : q11EdgeS001G025082E2AtanP4 = N3.frac (68080457474385910174632492523590719745971190138221735000130339487766071355964961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7bb1ba6975ef2bee
  have hBridge3 : q11EdgeS001G025082E2AtanDown = N3.frac (9530766029) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9530766029 : Int) * (9530766029 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90835501099540428841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082E2AtanDown ^ 2) = (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) := pow_two q11EdgeS001G025082E2AtanDown
  have hBridge10 : (q11EdgeS001G025082E2AtanDown ^ 2) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68080457474385910174632492523590719745971190138221735000130339487766071355964961 : Int) * (90835501099540428841 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (6184122469771796750745577221170140852446832340453449396215816019731347645927977586743019581309840201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082E2AtanP4 * (q11EdgeS001G025082E2AtanDown ^ 2)) = N3.frac (6184122469771796750745577221170140852446832340453449396215816019731347645927977586743019581309840201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6184122469771796750745577221170140852446832340453449396215816019731347645927977586743019581309840201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (6184122469771796750745577221170140852446832340453449396215816019731347645927977586743019581309840201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082E2AtanP4 * (q11EdgeS001G025082E2AtanDown ^ 2)) = q11EdgeS001G025082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082E2AtanDown ^ 2) 4 q11EdgeS001G025082E2AtanP4 q11EdgeS001G025082E2AtanP5 q11EdgeS001G025082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8e21662b99359ce1 : q11EdgeS001G025082E2AtanP6 = N3.frac (561737863402648716170495338395482693651932015785022638404175217573137698013854516295099858305326016474617463100721637041) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G025082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E2AtanP6_exact : (q11EdgeS001G025082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G025082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G025082E2AtanP6 = N3.frac (561737863402648716170495338395482693651932015785022638404175217573137698013854516295099858305326016474617463100721637041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8e21662b99359ce1
  have hBridge2 : q11EdgeS001G025082E2AtanP5 = N3.frac (6184122469771796750745577221170140852446832340453449396215816019731347645927977586743019581309840201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_13bd89d1d19ef2eb
  have hBridge3 : q11EdgeS001G025082E2AtanDown = N3.frac (9530766029) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9530766029 : Int) * (9530766029 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90835501099540428841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082E2AtanDown ^ 2) = (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanDown) := pow_two q11EdgeS001G025082E2AtanDown
  have hBridge10 : (q11EdgeS001G025082E2AtanDown ^ 2) = N3.frac (90835501099540428841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6184122469771796750745577221170140852446832340453449396215816019731347645927977586743019581309840201 : Int) * (90835501099540428841 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (561737863402648716170495338395482693651932015785022638404175217573137698013854516295099858305326016474617463100721637041 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082E2AtanP5 * (q11EdgeS001G025082E2AtanDown ^ 2)) = N3.frac (561737863402648716170495338395482693651932015785022638404175217573137698013854516295099858305326016474617463100721637041) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (561737863402648716170495338395482693651932015785022638404175217573137698013854516295099858305326016474617463100721637041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (561737863402648716170495338395482693651932015785022638404175217573137698013854516295099858305326016474617463100721637041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082E2AtanP5 * (q11EdgeS001G025082E2AtanDown ^ 2)) = q11EdgeS001G025082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082E2AtanDown ^ 2) 5 q11EdgeS001G025082E2AtanP5 q11EdgeS001G025082E2AtanP6 q11EdgeS001G025082E2AtanP5_exact hBridge19
def q11EdgeS001G025082E2AtanSeries : QI := ⟨((79850653880401260384752846103261389577025214605004394615775974092530295687692245249212951937625347783848478363829862814964678062793764469126067628035291 : Rat) / (45045 * 2 ^ 494)), ((79850653882496649243351944865734800853908049323949724180020895493545999869758481712518834587350015829237376225798538796825167416402087872479890247234341 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G025082E2AtanShifted : QI := ⟨((61441237200007856512667887875028625127603286562907019703936466417107063729271426195740445561313749244983337547542816423241710559185469480989275957085909735694576371691 : Rat) / (4295825958251953125 * 2 ^ 494)), ((61441237200207688366840299556239115805541136444853612481508848288439328829954383447115401309783095836149481062926471208929626092972458610490656028533636842295836030997 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS001G025082E2AtanPositive : QI := ⟨((283690115022659575933341694701112617296801838902366190820299126387940488211572376007620800866130466811650321150948779226098289376729607802183290768995448795981171902443 : Rat) / (4295825958251953125 * 2 ^ 494)), ((283690115022859407788612693596768294459603626653188042787265614535337937886399479549982669661280566077490833325805051166793192442644438817062213450321875440173227194389 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS001G025082E2AtanValue : QI := ⟨((1419644139541 : Rat) / 1099511627776), ((1419644139543 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c8d4000c40be6d72 : q11EdgeS001G025082E2AtanSeries.lo = N3.frac (79850653880401260384752846103261389577025214605004394615775974092530295687692245249212951937625347783848478363829862814964678062793764469126067628035291) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G025082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cffe7c870025b52f : q11EdgeS001G025082E2AtanSeries.hi = N3.frac (79850653882496649243351944865734800853908049323949724180020895493545999869758481712518834587350015829237376225798538796825167416402087872479890247234341) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G025082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E2AtanSeries_exact : atser q11EdgeS001G025082E2AtanRatio = q11EdgeS001G025082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G025082E2AtanRatio q11EdgeS001G025082E2AtanDown q11EdgeS001G025082E2AtanUp q11EdgeS001G025082E2AtanH0 q11EdgeS001G025082E2AtanP6 q11EdgeS001G025082E2AtanSeries
    q11EdgeS001G025082E2AtanDown_exact q11EdgeS001G025082E2AtanUp_exact q11EdgeS001G025082E2AtanH0_exact q11EdgeS001G025082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082E2AtanDown = N3.frac (9530766029) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G025082E2AtanUp = N3.frac (38123064117) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G025082E2AtanH0 = N3.frac (8529579981109841219932029925703205633861125490075675154210725299098446631966280011014868797988513420581222480391929133) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a8c4a2e5fba947c3
  have hBridge7 : q11EdgeS001G025082E2AtanP6 = N3.frac (561737863402648716170495338395482693651932015785022638404175217573137698013854516295099858305326016474617463100721637041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8e21662b99359ce1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (9530766029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9530766029 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G025082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (9530766029 : Int) * (8529579981109841219932029925703205633861125490075675154210725299098446631966280011014868797988513420581222480391929133 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (81293431125600136416512108504903506191605026924519221398990916988098339486613687002482257353760987241086104651410516786571822857 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanH0) = N3.frac (81293431125600136416512108504903506191605026924519221398990916988098339486613687002482257353760987241086104651410516786571822857) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9530766029 : Int) * (561737863402648716170495338395482693651932015785022638404175217573137698013854516295099858305326016474617463100721637041 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (5353792145721006732698219943282525823715247606261385529098463935409744595169705395253564668699114707586178458090518783695630880189 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanP6) = N3.frac (5353792145721006732698219943282525823715247606261385529098463935409744595169705395253564668699114707586178458090518783695630880189) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5353792145721006732698219943282525823715247606261385529098463935409744595169705395253564668699114707586178458090518783695630880189 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (5353792145721006732698219943282525823715247606261385529098463935409744595169705395253564668699114707586178458090518783695630880189 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanP6) / (13 : Rat)) = N3.frac (5353792145721006732698219943282525823715247606261385529098463935409744595169705395253564668699114707586178458090518783695630880189) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((81293431125600136416512108504903506191605026924519221398990916988098339486613687002482257353760987241086104651410516786571822857 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (5353792145721006732698219943282525823715247606261385529098463935409744595169705395253564668699114707586178458090518783695630880189 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (79850653880401260384752846103261389577025214605004394615775974092530295687692245249212951937625347783848478363829862814964678062793764469126067628035291 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanH0) - ((q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanP6) / (13 : Rat))) = N3.frac (79850653880401260384752846103261389577025214605004394615775974092530295687692245249212951937625347783848478363829862814964678062793764469126067628035291) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((81293431125600136416512108504903506191605026924519221398990916988098339486613687002482257353760987241086104651410516786571822857 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (5353792145721006732698219943282525823715247606261385529098463935409744595169705395253564668699114707586178458090518783695630880189 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (79850653880401260421854625673107966234623878811952298574122640003921697404344600321602481982151406172955681517914727738536894777361059640136789627745061 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanH0) + ((q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanP6) / (13 : Rat))) = N3.frac (79850653880401260421854625673107966234623878811952298574122640003921697404344600321602481982151406172955681517914727738536894777361059640136789627745061) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((38123064117 : Int) * 274877906944 - (9530766029 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G025082E2AtanUp - q11EdgeS001G025082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((79850653880401260421854625673107966234623878811952298574122640003921697404344600321602481982151406172955681517914727738536894777361059640136789627745061 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (79850653882496649243351944865734800853908049323949724180020895493545999869758481712518834587350015829237376225798538796825167416402087872479890247234341 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanH0) + ((q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G025082E2AtanUp - q11EdgeS001G025082E2AtanDown)) = N3.frac (79850653882496649243351944865734800853908049323949724180020895493545999869758481712518834587350015829237376225798538796825167416402087872479890247234341) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G025082E2AtanSeries.lo = N3.frac (79850653880401260384752846103261389577025214605004394615775974092530295687692245249212951937625347783848478363829862814964678062793764469126067628035291) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c8d4000c40be6d72
  have hBridge52 : q11EdgeS001G025082E2AtanSeries.hi = N3.frac (79850653882496649243351944865734800853908049323949724180020895493545999869758481712518834587350015829237376225798538796825167416402087872479890247234341) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cffe7c870025b52f
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (79850653880401260384752846103261389577025214605004394615775974092530295687692245249212951937625347783848478363829862814964678062793764469126067628035291 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (79850653880401260384752846103261389577025214605004394615775974092530295687692245249212951937625347783848478363829862814964678062793764469126067628035291 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanH0) - ((q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanP6) / (13 : Rat))) = q11EdgeS001G025082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (79850653882496649243351944865734800853908049323949724180020895493545999869758481712518834587350015829237376225798538796825167416402087872479890247234341 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (79850653882496649243351944865734800853908049323949724180020895493545999869758481712518834587350015829237376225798538796825167416402087872479890247234341 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanH0) + ((q11EdgeS001G025082E2AtanDown * q11EdgeS001G025082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G025082E2AtanUp - q11EdgeS001G025082E2AtanDown)) = q11EdgeS001G025082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_14d37b368a39af43 : q11EdgeS001G025082E2AtanShifted.lo = N3.frac (61441237200007856512667887875028625127603286562907019703936466417107063729271426195740445561313749244983337547542816423241710559185469480989275957085909735694576371691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G025082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_515526d4a5c74a9f : q11EdgeS001G025082E2AtanShifted.hi = N3.frac (61441237200207688366840299556239115805541136444853612481508848288439328829954383447115401309783095836149481062926471208929626092972458610490656028533636842295836030997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G025082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E2AtanShifted_exact : atanS q11EdgeS001G025082E2AtanReduced = q11EdgeS001G025082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G025082E2AtanReduced q11EdgeS001G025082E2AtanRatio q11EdgeS001G025082E2AtanIndex q11EdgeS001G025082E2AtanSeries q11EdgeS001G025082E2AtanShifted
    q11EdgeS001G025082E2AtanIndex_exact q11EdgeS001G025082E2AtanRatio_exact q11EdgeS001G025082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G025082E2AtanSeries.lo = N3.frac (79850653880401260384752846103261389577025214605004394615775974092530295687692245249212951937625347783848478363829862814964678062793764469126067628035291) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c8d4000c40be6d72
  have hBridge9 : q11EdgeS001G025082E2AtanSeries.hi = N3.frac (79850653882496649243351944865734800853908049323949724180020895493545999869758481712518834587350015829237376225798538796825167416402087872479890247234341) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cffe7c870025b52f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (79850653880401260384752846103261389577025214605004394615775974092530295687692245249212951937625347783848478363829862814964678062793764469126067628035291 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (61441237200007856512667887875028625127603286562907019703936466417107063729271426195740445561313749244983337547542816423241710559185469480989275957085909735694576371691 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G025082E2AtanSeries.lo) = N3.frac (61441237200007856512667887875028625127603286562907019703936466417107063729271426195740445561313749244983337547542816423241710559185469480989275957085909735694576371691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (79850653882496649243351944865734800853908049323949724180020895493545999869758481712518834587350015829237376225798538796825167416402087872479890247234341 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (61441237200207688366840299556239115805541136444853612481508848288439328829954383447115401309783095836149481062926471208929626092972458610490656028533636842295836030997 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G025082E2AtanSeries.hi) = N3.frac (61441237200207688366840299556239115805541136444853612481508848288439328829954383447115401309783095836149481062926471208929626092972458610490656028533636842295836030997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G025082E2AtanShifted.lo = N3.frac (61441237200007856512667887875028625127603286562907019703936466417107063729271426195740445561313749244983337547542816423241710559185469480989275957085909735694576371691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14d37b368a39af43
  have hBridge21 : q11EdgeS001G025082E2AtanShifted.hi = N3.frac (61441237200207688366840299556239115805541136444853612481508848288439328829954383447115401309783095836149481062926471208929626092972458610490656028533636842295836030997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_515526d4a5c74a9f
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (61441237200007856512667887875028625127603286562907019703936466417107063729271426195740445561313749244983337547542816423241710559185469480989275957085909735694576371691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (61441237200007856512667887875028625127603286562907019703936466417107063729271426195740445561313749244983337547542816423241710559185469480989275957085909735694576371691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G025082E2AtanSeries.lo) = q11EdgeS001G025082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (61441237200207688366840299556239115805541136444853612481508848288439328829954383447115401309783095836149481062926471208929626092972458610490656028533636842295836030997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (61441237200207688366840299556239115805541136444853612481508848288439328829954383447115401309783095836149481062926471208929626092972458610490656028533636842295836030997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G025082E2AtanSeries.hi) = q11EdgeS001G025082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G025082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_886877262ab0a852 : q11EdgeS001G025082E2AtanPositive.lo = N3.frac (283690115022659575933341694701112617296801838902366190820299126387940488211572376007620800866130466811650321150948779226098289376729607802183290768995448795981171902443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G025082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e76223ee58d437e9 : q11EdgeS001G025082E2AtanPositive.hi = N3.frac (283690115022859407788612693596768294459603626653188042787265614535337937886399479549982669661280566077490833325805051166793192442644438817062213450321875440173227194389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G025082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E2AtanPositive_exact : atanP q11EdgeS001G025082E2AtanMagnitude = q11EdgeS001G025082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G025082E2AtanMagnitude q11EdgeS001G025082E2AtanReduced q11EdgeS001G025082E2AtanShifted q11EdgeS001G025082E2AtanPositive
    q11EdgeS001G025082E2AtanReduced_exact q11EdgeS001G025082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082E2AtanMagnitude = N3.frac (501205109170449921329) (143927009525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt7 : (1 : Int) * 143927009525000000000 < (501205109170449921329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 357278099645449921328 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G025082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G025082E2AtanShifted.lo = N3.frac (61441237200007856512667887875028625127603286562907019703936466417107063729271426195740445561313749244983337547542816423241710559185469480989275957085909735694576371691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14d37b368a39af43
  have hBridge24 : q11EdgeS001G025082E2AtanShifted.hi = N3.frac (61441237200207688366840299556239115805541136444853612481508848288439328829954383447115401309783095836149481062926471208929626092972458610490656028533636842295836030997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_515526d4a5c74a9f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (61441237200207688366840299556239115805541136444853612481508848288439328829954383447115401309783095836149481062926471208929626092972458610490656028533636842295836030997 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (283690115022659575933341694701112617296801838902366190820299126387940488211572376007620800866130466811650321150948779226098289376729607802183290768995448795981171902443 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082E2AtanShifted.hi) = N3.frac (283690115022659575933341694701112617296801838902366190820299126387940488211572376007620800866130466811650321150948779226098289376729607802183290768995448795981171902443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (61441237200007856512667887875028625127603286562907019703936466417107063729271426195740445561313749244983337547542816423241710559185469480989275957085909735694576371691 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (283690115022859407788612693596768294459603626653188042787265614535337937886399479549982669661280566077490833325805051166793192442644438817062213450321875440173227194389 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082E2AtanShifted.lo) = N3.frac (283690115022859407788612693596768294459603626653188042787265614535337937886399479549982669661280566077490833325805051166793192442644438817062213450321875440173227194389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G025082E2AtanPositive.lo = N3.frac (283690115022659575933341694701112617296801838902366190820299126387940488211572376007620800866130466811650321150948779226098289376729607802183290768995448795981171902443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_886877262ab0a852
  have hBridge46 : q11EdgeS001G025082E2AtanPositive.hi = N3.frac (283690115022859407788612693596768294459603626653188042787265614535337937886399479549982669661280566077490833325805051166793192442644438817062213450321875440173227194389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e76223ee58d437e9
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (283690115022659575933341694701112617296801838902366190820299126387940488211572376007620800866130466811650321150948779226098289376729607802183290768995448795981171902443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (283690115022659575933341694701112617296801838902366190820299126387940488211572376007620800866130466811650321150948779226098289376729607802183290768995448795981171902443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082E2AtanShifted.hi) = q11EdgeS001G025082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (283690115022859407788612693596768294459603626653188042787265614535337937886399479549982669661280566077490833325805051166793192442644438817062213450321875440173227194389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (283690115022859407788612693596768294459603626653188042787265614535337937886399479549982669661280566077490833325805051166793192442644438817062213450321875440173227194389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082E2AtanShifted.lo) = q11EdgeS001G025082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G025082E2AtanValue_exact : atanI q11EdgeS001G025082E2AtanArgument = q11EdgeS001G025082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G025082E2AtanArgument q11EdgeS001G025082E2AtanMagnitude q11EdgeS001G025082E2AtanPositive q11EdgeS001G025082E2AtanValue
    q11EdgeS001G025082E2AtanMagnitude_exact q11EdgeS001G025082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082E2AtanArgument = N3.frac (501205109170449921329) (143927009525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt7 : (0 : Int) * 143927009525000000000 ≤ (501205109170449921329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 501205109170449921329 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G025082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082E2AtanPositive.lo = N3.frac (283690115022659575933341694701112617296801838902366190820299126387940488211572376007620800866130466811650321150948779226098289376729607802183290768995448795981171902443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_886877262ab0a852
  have hBridge10 : q11EdgeS001G025082E2AtanPositive.hi = N3.frac (283690115022859407788612693596768294459603626653188042787265614535337937886399479549982669661280566077490833325805051166793192442644438817062213450321875440173227194389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e76223ee58d437e9
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1419644139541 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (283690115022659575933341694701112617296801838902366190820299126387940488211572376007620800866130466811650321150948779226098289376729607802183290768995448795981171902443 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 168938856392901947970244164148491326197420009213105604006646280345302831709395352391616256222342431563816818467258028715089284560689827967793854356917645503177601056768 rfl
  have hInt13 : (283690115022659575933341694701112617296801838902366190820299126387940488211572376007620800866130466811650321150948779226098289376729607802183290768995448795981171902443 : Int) * 1099511627776 < ((1419644139541 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 50778586496135349002543409626560511681401245999931310822182977852079777626755182543257475672180999437580687958310348360419237415050079550365272171082354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS001G025082E2AtanPositive.lo) = N3.frac (1419644139541) 1099511627776 := root129_rdn_cert (1419644139541 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1419644139543 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (283690115022859407788612693596768294459603626653188042787265614535337937886399479549982669661280566077490833325805051166793192442644438817062213450321875440173227194389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 168938861974378692365328562461182495067591091990299452964997532148110729598838948045568062360103094744184812398057058230129634334444273348100606189981535917718963748863 rfl
  have hInt17 : (283690115022859407788612693596768294459603626653188042787265614535337937886399479549982669661280566077490833325805051166793192442644438817062213450321875440173227194389 : Int) * 1099511627776 ≤ (1419644139543 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 50778580914658604607459011313869342811230163222737461863831726049271879737311586889305669534420336257212694027511318845378887641295634170058520338018464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS001G025082E2AtanPositive.hi) = N3.frac (1419644139543) 1099511627776 := root129_rup_cert (1419644139543 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G025082E2AtanValue.lo = N3.frac (1419644139541) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G025082E2AtanValue.hi = N3.frac (1419644139543) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1419644139541 : Int) * 1099511627776 = (1419644139541 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G025082E2AtanPositive.lo) = q11EdgeS001G025082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1419644139543 : Int) * 1099511627776 = (1419644139543 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G025082E2AtanPositive.hi) = q11EdgeS001G025082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G025082E2 : EV := ⟨⟨((-662275703189 : Rat) / 1099511627776), ((-662275702975 : Rat) / 1099511627776)⟩, ⟨((-1928080066417 : Rat) / 2199023255552), ((-241010008169 : Rat) / 274877906944)⟩, ⟨((1419644139541 : Rat) / 1099511627776), ((1419644139543 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G025082E2AtU_exact : edge q11EdgeS001G025082E2U q11EdgeS001G025082Y = q11EdgeS001G025082E2 := by
  refine q11Edge082_exact q11EdgeS001G025082E2U q11EdgeS001G025082Y q11EdgeS001G025082E2LogArgument q11EdgeS001G025082E2AtanArgument q11EdgeS001G025082E2LogValue q11EdgeS001G025082E2AtanValue q11EdgeS001G025082E2
    q11EdgeS001G025082E2LogArgument_exact q11EdgeS001G025082E2AtanArgument_exact q11EdgeS001G025082E2LogValue_exact q11EdgeS001G025082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082E2U = N3.frac (501205109170449921329) (1253160120374639605000) := rfl
  have hBridge5 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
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
  have hInt17 : 0 < (1253160120374639605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253160120374639604999 rfl
  have hInt18 : (0 : Int) * 1253160120374639605000 ≤ (501205109170449921329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 501205109170449921329 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G025082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250632024074927921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250632024074927920 rfl
  have hInt22 : (0 : Int) * 250632024074927921 ≤ (28785401905000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28785401905000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G025082E2LogValue.lo = N3.frac (-1928080066417) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G025082E2LogValue.hi = N3.frac (-241010008169) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1928080066417 : Int) * (2199023255552 : Int) = (-1928080066417 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E2LogValue.lo) = N3.frac (-1928080066417) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-241010008169 : Int) * (274877906944 : Int) = (-241010008169 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E2LogValue.hi) = N3.frac (-241010008169) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G025082E2AtanValue.lo = N3.frac (1419644139541) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G025082E2AtanValue.hi = N3.frac (1419644139543) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1928080066417 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4127103321969 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4127103321969) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (501205109170449921329 : Int) * (-4127103321969 : Int) * (2755728247634176190085815336960000 : Int) = (-2068525271045199176167270607376801 : Int) * 1253160120374639605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E2LogValue.lo) - (1 : Rat))) = N3.frac (-2068525271045199176167270607376801) (2755728247634176190085815336960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28785401905000000 : Int) * (1419644139541 : Int) * (4305825386928400297009086464 : Int) = (638516048730712300400078125 : Int) * 250632024074927921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G025082Y * q11EdgeS001G025082E2AtanValue.lo) = N3.frac (638516048730712300400078125) (4305825386928400297009086464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2068525271045199176167270607376801 : Int) * 4305825386928400297009086464 + (638516048730712300400078125 : Int) * 2755728247634176190085815336960000) * (2755728247634176190085815336960000 : Int) = (-1659874999857543303911220607376801 : Int) * 2755728247634176190085815336960000 * 4305825386928400297009086464 := rfl
  have hBridge57 : ((q11EdgeS001G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082E2AtanValue.lo)) = N3.frac (-1659874999857543303911220607376801) (2755728247634176190085815336960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-241010008169 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-515887915113 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E2LogValue.hi) - (1 : Rat)) = N3.frac (-515887915113) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344466030954272023760726917120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (501205109170449921329 : Int) * (-515887915113 : Int) * (344466030954272023760726917120000 : Int) = (-258565658813926966862592680145177 : Int) * 1253160120374639605000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E2LogValue.hi) - (1 : Rat))) = N3.frac (-258565658813926966862592680145177) (344466030954272023760726917120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28785401905000000 : Int) * (1419644139543 : Int) * (4305825386928400297009086464 : Int) = (638516048731611844209609375 : Int) * 250632024074927921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G025082Y * q11EdgeS001G025082E2AtanValue.hi) = N3.frac (638516048731611844209609375) (4305825386928400297009086464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344466030954272023760726917120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344466030954272023760726917120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-258565658813926966862592680145177 : Int) * 4305825386928400297009086464 + (638516048731611844209609375 : Int) * 344466030954272023760726917120000) * (344466030954272023760726917120000 : Int) = (-207484374915398019325823930145177 : Int) * 344466030954272023760726917120000 * 4305825386928400297009086464 := rfl
  have hBridge77 : ((q11EdgeS001G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082E2AtanValue.hi)) = N3.frac (-207484374915398019325823930145177) (344466030954272023760726917120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2755728247634176190085815336960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-662275703189 : Int) * 2755728247634176190085815336960000 ≤ (-1659874999857543303911220607376801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1659555721969045131683120675815424 rfl
  have hInt80 : (-1659874999857543303911220607376801 : Int) * 1099511627776 < ((-662275703189 : Int)+1) * 2755728247634176190085815336960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1096172525665131058402694661144575 rfl
  have hBridge81 : (rdn ((q11EdgeS001G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082E2AtanValue.lo))) = N3.frac (-662275703189) 1099511627776 := root129_rdn_cert (-662275703189 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344466030954272023760726917120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-662275702975 : Int)-1) * 344466030954272023760726917120000 < (-207484374915398019325823930145177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277942130602618710116010083483647 rfl
  have hInt84 : (-207484374915398019325823930145177 : Int) * 1099511627776 ≤ (-662275702975 : Int) * 344466030954272023760726917120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66523900351653313644716833636352 rfl
  have hBridge85 : (rup ((q11EdgeS001G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082E2AtanValue.hi))) = N3.frac (-662275702975) 1099511627776 := root129_rup_cert (-662275702975 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G025082E2.g.lo = N3.frac (-662275703189) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-662275703189 : Int) * 1099511627776 = (-662275703189 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082E2AtanValue.lo))) = q11EdgeS001G025082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G025082E2.g.hi = N3.frac (-662275702975) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-662275702975 : Int) * 1099511627776 = (-662275702975 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082E2AtanValue.hi))) = q11EdgeS001G025082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G025082E2.l.lo = N3.frac (-1928080066417) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1928080066417 : Int) * 2199023255552 = (-1928080066417 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E2LogValue.lo) = q11EdgeS001G025082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G025082E2.l.hi = N3.frac (-241010008169) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-241010008169 : Int) * 274877906944 = (-241010008169 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E2LogValue.hi) = q11EdgeS001G025082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G025082E2.a.lo = N3.frac (1419644139541) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1419644139541 : Int) * 1099511627776 = (1419644139541 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G025082E2AtanValue.lo = q11EdgeS001G025082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G025082E2.a.hi = N3.frac (1419644139543) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1419644139543 : Int) * 1099511627776 = (1419644139543 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G025082E2AtanValue.hi = q11EdgeS001G025082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G025082E2_exact : edge (q11EdgeS001G025082X - 2) q11EdgeS001G025082Y = q11EdgeS001G025082E2 := by
  rw [q11EdgeS001G025082E2U_exact]
  exact q11EdgeS001G025082E2AtU_exact

end Li2Lean.P0.Q11Data
end
