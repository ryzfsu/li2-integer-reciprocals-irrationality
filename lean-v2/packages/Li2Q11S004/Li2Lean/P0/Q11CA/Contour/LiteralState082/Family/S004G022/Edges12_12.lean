/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G022.Coordinates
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
def q11EdgeS004G022082F03U : Rat := ((32258552993944587598269 : Rat) / 5813945009834792405000)
def q11EdgeS004G022082F03LogArgument : Rat := ((1061956286393504490495777008869037597731796361 : Rat) / 33801956577382884354898591649445684025000000)
def q11EdgeS004G022082F03AtanArgument : Rat := ((10752850997981529199423 : Rat) / 1539915045650000000000)
theorem q11EdgeS004G022082F03U_exact : q11EdgeS004G022082X + frequencyEdge 3 = q11EdgeS004G022082F03U := by
  have hBridge1 : q11EdgeS004G022082X = N3.frac (11909745459522814180769) (5813945009834792405000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11909745459522814180769 : Int) * 2 + (7 : Int) * 5813945009834792405000) * (5813945009834792405000 : Int) = (32258552993944587598269 : Int) * 5813945009834792405000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G022082X + frequencyEdge 3) = N3.frac (32258552993944587598269) (5813945009834792405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G022082F03U = N3.frac (32258552993944587598269) (5813945009834792405000) := rfl
  have hInt9 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32258552993944587598269 : Int) * 5813945009834792405000 = (32258552993944587598269 : Int) * 5813945009834792405000 := rfl
  have hBridge12 : (q11EdgeS004G022082X + frequencyEdge 3) = q11EdgeS004G022082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G022082F03LogArgument_exact : q11EdgeS004G022082F03U ^ 2 + q11EdgeS004G022082Y ^ 2 = q11EdgeS004G022082F03LogArgument := by
  have hBridge1 : q11EdgeS004G022082F03U = N3.frac (32258552993944587598269) (5813945009834792405000) := rfl
  have hInt2 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32258552993944587598269 : Int) * (32258552993944587598269 : Int) * (33801956577382884354898591649445684025000000 : Int) = (1040614241263131316240474508869037597731796361 : Int) * 5813945009834792405000 * 5813945009834792405000 := rfl
  have hBridge6 : (q11EdgeS004G022082F03U * q11EdgeS004G022082F03U) = N3.frac (1040614241263131316240474508869037597731796361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F03U ^ 2) = (q11EdgeS004G022082F03U * q11EdgeS004G022082F03U) := pow_two q11EdgeS004G022082F03U
  have hBridge8 : (q11EdgeS004G022082F03U ^ 2) = N3.frac (1040614241263131316240474508869037597731796361) (33801956577382884354898591649445684025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt10 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1352078263095315374195943665977827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (923949027390000000 : Int) * (923949027390000000 : Int) * (1352078263095315374195943665977827361 : Int) = (853681805214926970212100000000000000 : Int) * 1162789001966958481 * 1162789001966958481 := rfl
  have hBridge14 : (q11EdgeS004G022082Y * q11EdgeS004G022082Y) = N3.frac (853681805214926970212100000000000000) (1352078263095315374195943665977827361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G022082Y ^ 2) = (q11EdgeS004G022082Y * q11EdgeS004G022082Y) := pow_two q11EdgeS004G022082Y
  have hBridge16 : (q11EdgeS004G022082Y ^ 2) = N3.frac (853681805214926970212100000000000000) (1352078263095315374195943665977827361) := hBridge15.trans hBridge14
  have hInt17 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1352078263095315374195943665977827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1040614241263131316240474508869037597731796361 : Int) * 1352078263095315374195943665977827361 + (853681805214926970212100000000000000 : Int) * 33801956577382884354898591649445684025000000) * (33801956577382884354898591649445684025000000 : Int) = (1061956286393504490495777008869037597731796361 : Int) * 33801956577382884354898591649445684025000000 * 1352078263095315374195943665977827361 := rfl
  have hBridge21 : ((q11EdgeS004G022082F03U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = N3.frac (1061956286393504490495777008869037597731796361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G022082F03LogArgument = N3.frac (1061956286393504490495777008869037597731796361) (33801956577382884354898591649445684025000000) := rfl
  have hInt23 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1061956286393504490495777008869037597731796361 : Int) * 33801956577382884354898591649445684025000000 = (1061956286393504490495777008869037597731796361 : Int) * 33801956577382884354898591649445684025000000 := rfl
  have hBridge26 : ((q11EdgeS004G022082F03U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = q11EdgeS004G022082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G022082F03AtanArgument_exact : q11EdgeS004G022082F03U / q11EdgeS004G022082Y = q11EdgeS004G022082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G022082F03U = N3.frac (32258552993944587598269) (5813945009834792405000) := rfl
  have hBridge2 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1539915045650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923949027390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32258552993944587598269 : Int) * 1162789001966958481 * (1539915045650000000000 : Int) = (10752850997981529199423 : Int) * 5813945009834792405000 * (923949027390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G022082F03U / q11EdgeS004G022082Y) = N3.frac (10752850997981529199423) (1539915045650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G022082F03AtanArgument = N3.frac (10752850997981529199423) (1539915045650000000000) := rfl
  have hInt10 : (1539915045650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1539915045650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10752850997981529199423 : Int) * 1539915045650000000000 = (10752850997981529199423 : Int) * 1539915045650000000000 := rfl
  have hBridge13 : (q11EdgeS004G022082F03U / q11EdgeS004G022082Y) = q11EdgeS004G022082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G022082F03LogK : Int := 5
def q11EdgeS004G022082F03LogDown : Rat := ((1079480120483 : Rat) / 1099511627776)
def q11EdgeS004G022082F03LogUp : Rat := ((269870030121 : Rat) / 274877906944)
def q11EdgeS004G022082F03LogY : Rat := ((-20031507293 : Rat) / 2178991748259)
theorem q11EdgeS004G022082F03LogK_exact : logRed q11EdgeS004G022082F03LogArgument = q11EdgeS004G022082F03LogK := by
  have hBridge1 : q11EdgeS004G022082F03LogArgument = N3.frac (1061956286393504490495777008869037597731796361) (33801956577382884354898591649445684025000000) := rfl
  have hInt2 : (33801956577382884354898591649445684025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-961882571424612996211022544634585125442759 : Int) * 1061956286393504490495777008869037597731796361 + (30219470910160097831072553747893450212326982 : Int) * 33801956577382884354898591649445684025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G022082F03LogArgument.num = (1061956286393504490495777008869037597731796361 : Int) ∧ q11EdgeS004G022082F03LogArgument.den = (33801956577382884354898591649445684025000000 : Nat) := N3.canonical hInt2 (-961882571424612996211022544634585125442759) (30219470910160097831072553747893450212326982) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1061956286393504490495777008869037597731796361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1061956286393504490495777008869037597731796361 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1061956286393504490495777008869037597731796361 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 33801956577382884354898591649445684025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (33801956577382884354898591649445684025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 33801956577382884354898591649445684025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1081662610476252299356754932782261888800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1061956286393504490495777008869037597731796361 : Int) * 1 * (1081662610476252299356754932782261888800000000 : Int) = (1061956286393504490495777008869037597731796361 : Int) * 33801956577382884354898591649445684025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G022082F03LogArgument / pow2z (5 : Int)) = N3.frac (1061956286393504490495777008869037597731796361) (1081662610476252299356754932782261888800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1081662610476252299356754932782261888800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1081662610476252299356754932782261888799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1061956286393504490495777008869037597731796361 : Int) * 3 ≤ (4 : Int) * 1081662610476252299356754932782261888800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1140781582724495725939688704521934762004610917 rfl
  have hBridge42 : (q11EdgeS004G022082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1081662610476252299356754932782261888800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1081662610476252299356754932782261888799999999 rfl
  have hInt45 : (2 : Int) * 1081662610476252299356754932782261888800000000 ≤ (1061956286393504490495777008869037597731796361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1022543638228008872773821161042589015595389083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G022082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G022082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G022082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1061956286393504490495777008869037597731796361 : Int) - (Nat.log2 33801956577382884354898591649445684025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G022082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G022082F03LogDown_exact : rdn (q11EdgeS004G022082F03LogArgument / pow2z q11EdgeS004G022082F03LogK) = q11EdgeS004G022082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G022082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G022082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F03LogArgument = N3.frac (1061956286393504490495777008869037597731796361) (33801956577382884354898591649445684025000000) := rfl
  have hInt10 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1081662610476252299356754932782261888800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1061956286393504490495777008869037597731796361 : Int) * 1 * (1081662610476252299356754932782261888800000000 : Int) = (1061956286393504490495777008869037597731796361 : Int) * 33801956577382884354898591649445684025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F03LogArgument / pow2z q11EdgeS004G022082F03LogK) = N3.frac (1061956286393504490495777008869037597731796361) (1081662610476252299356754932782261888800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1081662610476252299356754932782261888800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1079480120483 : Int) * 1081662610476252299356754932782261888800000000 ≤ (1061956286393504490495777008869037597731796361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 617032698241702035811287761548954065263323136 rfl
  have hInt18 : (1061956286393504490495777008869037597731796361 : Int) * 1099511627776 < ((1079480120483 : Int)+1) * 1081662610476252299356754932782261888800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464629912234550263545467171233307823536676863 rfl
  have hBridge19 : (rdn (q11EdgeS004G022082F03LogArgument / pow2z q11EdgeS004G022082F03LogK)) = N3.frac (1079480120483) 1099511627776 := root129_rdn_cert (1079480120483 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082F03LogDown = N3.frac (1079480120483) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1079480120483 : Int) * 1099511627776 = (1079480120483 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G022082F03LogArgument / pow2z q11EdgeS004G022082F03LogK)) = q11EdgeS004G022082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082F03LogUp_exact : rup (q11EdgeS004G022082F03LogArgument / pow2z q11EdgeS004G022082F03LogK) = q11EdgeS004G022082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G022082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G022082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F03LogArgument = N3.frac (1061956286393504490495777008869037597731796361) (33801956577382884354898591649445684025000000) := rfl
  have hInt10 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1081662610476252299356754932782261888800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1061956286393504490495777008869037597731796361 : Int) * 1 * (1081662610476252299356754932782261888800000000 : Int) = (1061956286393504490495777008869037597731796361 : Int) * 33801956577382884354898591649445684025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F03LogArgument / pow2z q11EdgeS004G022082F03LogK) = N3.frac (1061956286393504490495777008869037597731796361) (1081662610476252299356754932782261888800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1081662610476252299356754932782261888800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1079480120484 : Int)-1) * 1081662610476252299356754932782261888800000000 < (1061956286393504490495777008869037597731796361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 617032698241702035811287761548954065263323135 rfl
  have hInt18 : (1061956286393504490495777008869037597731796361 : Int) * 1099511627776 ≤ (1079480120484 : Int) * 1081662610476252299356754932782261888800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 464629912234550263545467171233307823536676864 rfl
  have hBridge19 : (rup (q11EdgeS004G022082F03LogArgument / pow2z q11EdgeS004G022082F03LogK)) = N3.frac (1079480120484) 1099511627776 := root129_rup_cert (1079480120484 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082F03LogUp = N3.frac (269870030121) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1079480120484 : Int) * 274877906944 = (269870030121 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G022082F03LogArgument / pow2z q11EdgeS004G022082F03LogK)) = q11EdgeS004G022082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082F03LogY_exact : logCoordinate q11EdgeS004G022082F03LogDown = q11EdgeS004G022082F03LogY := by
  have hBridge1 : q11EdgeS004G022082F03LogDown = N3.frac (1079480120483) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1079480120483 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-20031507293 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G022082F03LogDown - (1 : Rat)) = N3.frac (-20031507293) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1079480120483 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2178991748259 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G022082F03LogDown + (1 : Rat)) = N3.frac (2178991748259) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-20031507293 : Int) * 1099511627776 * (2178991748259 : Int) = (-20031507293 : Int) * 1099511627776 * (2178991748259 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G022082F03LogDown - (1 : Rat)) / (q11EdgeS004G022082F03LogDown + (1 : Rat))) = N3.frac (-20031507293) (2178991748259) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G022082F03LogDown = ((q11EdgeS004G022082F03LogDown - (1 : Rat)) / (q11EdgeS004G022082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G022082F03LogDown = N3.frac (-20031507293) (2178991748259) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G022082F03LogY = N3.frac (-20031507293) (2178991748259) := rfl
  have hInt23 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-20031507293 : Int) * 2178991748259 = (-20031507293 : Int) * 2178991748259 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G022082F03LogDown = q11EdgeS004G022082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G022082F03LogH0 : Rat := ((132718290853033904784606345502812651283997782459921039937809435766842839194419243522655995258744376725009447492779394285519796 : Rat) / 132714552025769180754938575673165416324527331756585392122068267950301176070840901600032968800911490364772344635588559732167055)
def q11EdgeS004G022082F03LogH1 : Rat := ((9317687526320055619038406372876999246401152663300884072428977657207108984699752144769297560286102909 : Rat) / 27951645151214314571556965325330985507975227145244216823674702269002357317598340837106651922815189655)
def q11EdgeS004G022082F03LogH2 : Rat := ((1177476954837124239154671027928005830810239147054607081590679805283225628576 : Rat) / 5887029377966771709859551556103006924252118236124836501505114394511021244255)
def q11EdgeS004G022082F03LogH3 : Rat := ((247995371443159269011427068524664233885995295228135 : Rat) / 1735853492464413919155269520224441563631182167199197)
def q11EdgeS004G022082F03LogH4 : Rat := ((5803518531149867903836948 : Rat) / 52228055428788945524841891)
def q11EdgeS004G022082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082F03LogP1 : Rat := ((401261284429512187849 : Rat) / 4748005038980813229531081)
def q11EdgeS004G022082F03LogP2 : Rat := ((161010618382021880164358595742834663246801 : Rat) / 22543551850187193755263240522395344982223145028561)
def q11EdgeS004G022082F03LogP3 : Rat := ((64607327538760125119027295401788926943413231728692647360321049 : Rat) / 107036897781214031088355482838236489531856695202269754572820261718382204441)
def q11EdgeS004G022082F03LogP4 : Rat := ((25924419231761082175511355072643515909067768226012192700648038130178244387036733601 : Rat) / 508211730022078446755581187733290645599549584458985760430449132163679223956333469765575489505730721)
def q11EdgeS004G022082F03LogP5 : Rat := ((10402465759025599437923593887484609195540760767531389911479601811601408269010585498921155066896082214249 : Rat) / 2412991855013985104635246830421189387718678759210643493128513962732748655833470938182417614562027097541315357010701086039401)
def q11EdgeS004G022082F03LogP6 : Rat := ((4174106771700632446514293210167893288351370374807927038105263126395397393067669722841099821087926385791845061084664352460401 : Rat) / 11456897486626061171413569801201220409152635790771530147250231046291999714218725300532212603005498813504598475717788765633440235370949859510720122481)
theorem q11EdgeS004G022082F03LogH6_exact : hsum (q11EdgeS004G022082F03LogY ^ 2) 6 0 = q11EdgeS004G022082F03LogH6 := by
  have hBridge1 : q11EdgeS004G022082F03LogY = N3.frac (-20031507293) (2178991748259) := rfl
  have hInt2 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20031507293 : Int) * (-20031507293 : Int) * (4748005038980813229531081 : Int) = (401261284429512187849 : Int) * 2178991748259 * 2178991748259 := rfl
  have hBridge6 : (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) = N3.frac (401261284429512187849) (4748005038980813229531081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F03LogY ^ 2) = (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) := pow_two q11EdgeS004G022082F03LogY
  have hBridge8 : (q11EdgeS004G022082F03LogY ^ 2) = N3.frac (401261284429512187849) (4748005038980813229531081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G022082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G022082F03LogH5_exact : hsum (q11EdgeS004G022082F03LogY ^ 2) 5 1 = q11EdgeS004G022082F03LogH5 := by
  have hBridge1 : q11EdgeS004G022082F03LogY = N3.frac (-20031507293) (2178991748259) := rfl
  have hInt2 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20031507293 : Int) * (-20031507293 : Int) * (4748005038980813229531081 : Int) = (401261284429512187849 : Int) * 2178991748259 * 2178991748259 := rfl
  have hBridge6 : (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) = N3.frac (401261284429512187849) (4748005038980813229531081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F03LogY ^ 2) = (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) := pow_two q11EdgeS004G022082F03LogY
  have hBridge8 : (q11EdgeS004G022082F03LogY ^ 2) = N3.frac (401261284429512187849) (4748005038980813229531081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (401261284429512187849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4748005038980813229531081 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G022082F03LogY ^ 2) * q11EdgeS004G022082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082F03LogY ^ 2) * q11EdgeS004G022082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082F03LogY ^ 2) * q11EdgeS004G022082F03LogH6)) = q11EdgeS004G022082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F03LogY ^ 2) 5 0 q11EdgeS004G022082F03LogH6 q11EdgeS004G022082F03LogH5 q11EdgeS004G022082F03LogH6_exact hBridge32
theorem q11EdgeS004G022082F03LogH4_exact : hsum (q11EdgeS004G022082F03LogY ^ 2) 4 2 = q11EdgeS004G022082F03LogH4 := by
  have hBridge1 : q11EdgeS004G022082F03LogY = N3.frac (-20031507293) (2178991748259) := rfl
  have hInt2 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20031507293 : Int) * (-20031507293 : Int) * (4748005038980813229531081 : Int) = (401261284429512187849 : Int) * 2178991748259 * 2178991748259 := rfl
  have hBridge6 : (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) = N3.frac (401261284429512187849) (4748005038980813229531081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F03LogY ^ 2) = (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) := pow_two q11EdgeS004G022082F03LogY
  have hBridge8 : (q11EdgeS004G022082F03LogY ^ 2) = N3.frac (401261284429512187849) (4748005038980813229531081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F03LogH4 = N3.frac (5803518531149867903836948) (52228055428788945524841891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52228055428788945524841891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (401261284429512187849 : Int) * (1 : Int) * (52228055428788945524841891 : Int) = (401261284429512187849 : Int) * 4748005038980813229531081 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G022082F03LogY ^ 2) * q11EdgeS004G022082F03LogH5) = N3.frac (401261284429512187849) (52228055428788945524841891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52228055428788945524841891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52228055428788945524841891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52228055428788945524841891 + (401261284429512187849 : Int) * 9) * (52228055428788945524841891 : Int) = (5803518531149867903836948 : Int) * 9 * 52228055428788945524841891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082F03LogY ^ 2) * q11EdgeS004G022082F03LogH5)) = N3.frac (5803518531149867903836948) (52228055428788945524841891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52228055428788945524841891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52228055428788945524841891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5803518531149867903836948 : Int) * 52228055428788945524841891 = (5803518531149867903836948 : Int) * 52228055428788945524841891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082F03LogY ^ 2) * q11EdgeS004G022082F03LogH5)) = q11EdgeS004G022082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F03LogY ^ 2) 4 1 q11EdgeS004G022082F03LogH5 q11EdgeS004G022082F03LogH4 q11EdgeS004G022082F03LogH5_exact hBridge32
theorem q11EdgeS004G022082F03LogH3_exact : hsum (q11EdgeS004G022082F03LogY ^ 2) 3 3 = q11EdgeS004G022082F03LogH3 := by
  have hBridge1 : q11EdgeS004G022082F03LogY = N3.frac (-20031507293) (2178991748259) := rfl
  have hInt2 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20031507293 : Int) * (-20031507293 : Int) * (4748005038980813229531081 : Int) = (401261284429512187849 : Int) * 2178991748259 * 2178991748259 := rfl
  have hBridge6 : (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) = N3.frac (401261284429512187849) (4748005038980813229531081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F03LogY ^ 2) = (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) := pow_two q11EdgeS004G022082F03LogY
  have hBridge8 : (q11EdgeS004G022082F03LogY ^ 2) = N3.frac (401261284429512187849) (4748005038980813229531081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F03LogH3 = N3.frac (247995371443159269011427068524664233885995295228135) (1735853492464413919155269520224441563631182167199197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F03LogH4 = N3.frac (5803518531149867903836948) (52228055428788945524841891) := rfl
  have hInt19 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52228055428788945524841891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (247979070352059131307895645746348794804454595314171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (401261284429512187849 : Int) * (5803518531149867903836948 : Int) * (247979070352059131307895645746348794804454595314171 : Int) = (2328727300019671933060396902205583077242844852 : Int) * 4748005038980813229531081 * 52228055428788945524841891 := rfl
  have hBridge23 : ((q11EdgeS004G022082F03LogY ^ 2) * q11EdgeS004G022082F03LogH4) = N3.frac (2328727300019671933060396902205583077242844852) (247979070352059131307895645746348794804454595314171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (247979070352059131307895645746348794804454595314171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1735853492464413919155269520224441563631182167199197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 247979070352059131307895645746348794804454595314171 + (2328727300019671933060396902205583077242844852 : Int) * 7) * (1735853492464413919155269520224441563631182167199197 : Int) = (247995371443159269011427068524664233885995295228135 : Int) * 7 * 247979070352059131307895645746348794804454595314171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082F03LogY ^ 2) * q11EdgeS004G022082F03LogH4)) = N3.frac (247995371443159269011427068524664233885995295228135) (1735853492464413919155269520224441563631182167199197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1735853492464413919155269520224441563631182167199197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1735853492464413919155269520224441563631182167199197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (247995371443159269011427068524664233885995295228135 : Int) * 1735853492464413919155269520224441563631182167199197 = (247995371443159269011427068524664233885995295228135 : Int) * 1735853492464413919155269520224441563631182167199197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082F03LogY ^ 2) * q11EdgeS004G022082F03LogH4)) = q11EdgeS004G022082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F03LogY ^ 2) 3 2 q11EdgeS004G022082F03LogH4 q11EdgeS004G022082F03LogH3 q11EdgeS004G022082F03LogH4_exact hBridge32
theorem q11EdgeS004G022082F03LogH2_exact : hsum (q11EdgeS004G022082F03LogY ^ 2) 2 4 = q11EdgeS004G022082F03LogH2 := by
  have hBridge1 : q11EdgeS004G022082F03LogY = N3.frac (-20031507293) (2178991748259) := rfl
  have hInt2 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20031507293 : Int) * (-20031507293 : Int) * (4748005038980813229531081 : Int) = (401261284429512187849 : Int) * 2178991748259 * 2178991748259 := rfl
  have hBridge6 : (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) = N3.frac (401261284429512187849) (4748005038980813229531081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F03LogY ^ 2) = (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) := pow_two q11EdgeS004G022082F03LogY
  have hBridge8 : (q11EdgeS004G022082F03LogY ^ 2) = N3.frac (401261284429512187849) (4748005038980813229531081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F03LogH2 = N3.frac (1177476954837124239154671027928005830810239147054607081590679805283225628576) (5887029377966771709859551556103006924252118236124836501505114394511021244255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F03LogH3 = N3.frac (247995371443159269011427068524664233885995295228135) (1735853492464413919155269520224441563631182167199197) := rfl
  have hInt19 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1735853492464413919155269520224441563631182167199197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1177405875593354341971910311220601384850423647224967300301022878902204248851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (401261284429512187849 : Int) * (247995371443159269011427068524664233885995295228135 : Int) * (1177405875593354341971910311220601384850423647224967300301022878902204248851 : Int) = (14215848753979436552143341480889191963099965927956257931385276204275945 : Int) * 4748005038980813229531081 * 1735853492464413919155269520224441563631182167199197 := rfl
  have hBridge23 : ((q11EdgeS004G022082F03LogY ^ 2) * q11EdgeS004G022082F03LogH3) = N3.frac (14215848753979436552143341480889191963099965927956257931385276204275945) (1177405875593354341971910311220601384850423647224967300301022878902204248851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1177405875593354341971910311220601384850423647224967300301022878902204248851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5887029377966771709859551556103006924252118236124836501505114394511021244255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1177405875593354341971910311220601384850423647224967300301022878902204248851 + (14215848753979436552143341480889191963099965927956257931385276204275945 : Int) * 5) * (5887029377966771709859551556103006924252118236124836501505114394511021244255 : Int) = (1177476954837124239154671027928005830810239147054607081590679805283225628576 : Int) * 5 * 1177405875593354341971910311220601384850423647224967300301022878902204248851 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082F03LogY ^ 2) * q11EdgeS004G022082F03LogH3)) = N3.frac (1177476954837124239154671027928005830810239147054607081590679805283225628576) (5887029377966771709859551556103006924252118236124836501505114394511021244255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5887029377966771709859551556103006924252118236124836501505114394511021244255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5887029377966771709859551556103006924252118236124836501505114394511021244255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1177476954837124239154671027928005830810239147054607081590679805283225628576 : Int) * 5887029377966771709859551556103006924252118236124836501505114394511021244255 = (1177476954837124239154671027928005830810239147054607081590679805283225628576 : Int) * 5887029377966771709859551556103006924252118236124836501505114394511021244255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082F03LogY ^ 2) * q11EdgeS004G022082F03LogH3)) = q11EdgeS004G022082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F03LogY ^ 2) 2 3 q11EdgeS004G022082F03LogH3 q11EdgeS004G022082F03LogH2 q11EdgeS004G022082F03LogH3_exact hBridge32
theorem q11EdgeS004G022082F03LogH1_exact : hsum (q11EdgeS004G022082F03LogY ^ 2) 1 5 = q11EdgeS004G022082F03LogH1 := by
  have hBridge1 : q11EdgeS004G022082F03LogY = N3.frac (-20031507293) (2178991748259) := rfl
  have hInt2 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20031507293 : Int) * (-20031507293 : Int) * (4748005038980813229531081 : Int) = (401261284429512187849 : Int) * 2178991748259 * 2178991748259 := rfl
  have hBridge6 : (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) = N3.frac (401261284429512187849) (4748005038980813229531081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F03LogY ^ 2) = (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) := pow_two q11EdgeS004G022082F03LogY
  have hBridge8 : (q11EdgeS004G022082F03LogY ^ 2) = N3.frac (401261284429512187849) (4748005038980813229531081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F03LogH1 = N3.frac (9317687526320055619038406372876999246401152663300884072428977657207108984699752144769297560286102909) (27951645151214314571556965325330985507975227145244216823674702269002357317598340837106651922815189655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F03LogH2 = N3.frac (1177476954837124239154671027928005830810239147054607081590679805283225628576) (5887029377966771709859551556103006924252118236124836501505114394511021244255) := rfl
  have hInt19 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5887029377966771709859551556103006924252118236124836501505114394511021244255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27951645151214314571556965325330985507975227145244216823674702269002357317598340837106651922815189655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (401261284429512187849 : Int) * (1177476954837124239154671027928005830810239147054607081590679805283225628576 : Int) * (27951645151214314571556965325330985507975227145244216823674702269002357317598340837106651922815189655 : Int) = (472475915284095186084597766670743742743614886145131204076900872989878833638532400413586014373024 : Int) * 4748005038980813229531081 * 5887029377966771709859551556103006924252118236124836501505114394511021244255 := rfl
  have hBridge23 : ((q11EdgeS004G022082F03LogY ^ 2) * q11EdgeS004G022082F03LogH2) = N3.frac (472475915284095186084597766670743742743614886145131204076900872989878833638532400413586014373024) (27951645151214314571556965325330985507975227145244216823674702269002357317598340837106651922815189655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27951645151214314571556965325330985507975227145244216823674702269002357317598340837106651922815189655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27951645151214314571556965325330985507975227145244216823674702269002357317598340837106651922815189655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27951645151214314571556965325330985507975227145244216823674702269002357317598340837106651922815189655 + (472475915284095186084597766670743742743614886145131204076900872989878833638532400413586014373024 : Int) * 3) * (27951645151214314571556965325330985507975227145244216823674702269002357317598340837106651922815189655 : Int) = (9317687526320055619038406372876999246401152663300884072428977657207108984699752144769297560286102909 : Int) * 3 * 27951645151214314571556965325330985507975227145244216823674702269002357317598340837106651922815189655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082F03LogY ^ 2) * q11EdgeS004G022082F03LogH2)) = N3.frac (9317687526320055619038406372876999246401152663300884072428977657207108984699752144769297560286102909) (27951645151214314571556965325330985507975227145244216823674702269002357317598340837106651922815189655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27951645151214314571556965325330985507975227145244216823674702269002357317598340837106651922815189655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27951645151214314571556965325330985507975227145244216823674702269002357317598340837106651922815189655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9317687526320055619038406372876999246401152663300884072428977657207108984699752144769297560286102909 : Int) * 27951645151214314571556965325330985507975227145244216823674702269002357317598340837106651922815189655 = (9317687526320055619038406372876999246401152663300884072428977657207108984699752144769297560286102909 : Int) * 27951645151214314571556965325330985507975227145244216823674702269002357317598340837106651922815189655 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082F03LogY ^ 2) * q11EdgeS004G022082F03LogH2)) = q11EdgeS004G022082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F03LogY ^ 2) 1 4 q11EdgeS004G022082F03LogH2 q11EdgeS004G022082F03LogH1 q11EdgeS004G022082F03LogH2_exact hBridge32
theorem q11EdgeS004G022082F03LogH0_exact : hsum (q11EdgeS004G022082F03LogY ^ 2) 0 6 = q11EdgeS004G022082F03LogH0 := by
  have hBridge1 : q11EdgeS004G022082F03LogY = N3.frac (-20031507293) (2178991748259) := rfl
  have hInt2 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20031507293 : Int) * (-20031507293 : Int) * (4748005038980813229531081 : Int) = (401261284429512187849 : Int) * 2178991748259 * 2178991748259 := rfl
  have hBridge6 : (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) = N3.frac (401261284429512187849) (4748005038980813229531081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F03LogY ^ 2) = (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) := pow_two q11EdgeS004G022082F03LogY
  have hBridge8 : (q11EdgeS004G022082F03LogY ^ 2) = N3.frac (401261284429512187849) (4748005038980813229531081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F03LogH0 = N3.frac (132718290853033904784606345502812651283997782459921039937809435766842839194419243522655995258744376725009447492779394285519796) (132714552025769180754938575673165416324527331756585392122068267950301176070840901600032968800911490364772344635588559732167055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F03LogH1 = N3.frac (9317687526320055619038406372876999246401152663300884072428977657207108984699752144769297560286102909) (27951645151214314571556965325330985507975227145244216823674702269002357317598340837106651922815189655) := rfl
  have hInt19 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27951645151214314571556965325330985507975227145244216823674702269002357317598340837106651922815189655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (132714552025769180754938575673165416324527331756585392122068267950301176070840901600032968800911490364772344635588559732167055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (401261284429512187849 : Int) * (9317687526320055619038406372876999246401152663300884072428977657207108984699752144769297560286102909 : Int) * (132714552025769180754938575673165416324527331756585392122068267950301176070840901600032968800911490364772344635588559732167055 : Int) = (3738827264724029667769829647234959470450703335647815741167816541663123578341922623026457832886360237102857190834553352741 : Int) * 4748005038980813229531081 * 27951645151214314571556965325330985507975227145244216823674702269002357317598340837106651922815189655 := rfl
  have hBridge23 : ((q11EdgeS004G022082F03LogY ^ 2) * q11EdgeS004G022082F03LogH1) = N3.frac (3738827264724029667769829647234959470450703335647815741167816541663123578341922623026457832886360237102857190834553352741) (132714552025769180754938575673165416324527331756585392122068267950301176070840901600032968800911490364772344635588559732167055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (132714552025769180754938575673165416324527331756585392122068267950301176070840901600032968800911490364772344635588559732167055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (132714552025769180754938575673165416324527331756585392122068267950301176070840901600032968800911490364772344635588559732167055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 132714552025769180754938575673165416324527331756585392122068267950301176070840901600032968800911490364772344635588559732167055 + (3738827264724029667769829647234959470450703335647815741167816541663123578341922623026457832886360237102857190834553352741 : Int) * 1) * (132714552025769180754938575673165416324527331756585392122068267950301176070840901600032968800911490364772344635588559732167055 : Int) = (132718290853033904784606345502812651283997782459921039937809435766842839194419243522655995258744376725009447492779394285519796 : Int) * 1 * 132714552025769180754938575673165416324527331756585392122068267950301176070840901600032968800911490364772344635588559732167055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082F03LogY ^ 2) * q11EdgeS004G022082F03LogH1)) = N3.frac (132718290853033904784606345502812651283997782459921039937809435766842839194419243522655995258744376725009447492779394285519796) (132714552025769180754938575673165416324527331756585392122068267950301176070840901600032968800911490364772344635588559732167055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (132714552025769180754938575673165416324527331756585392122068267950301176070840901600032968800911490364772344635588559732167055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (132714552025769180754938575673165416324527331756585392122068267950301176070840901600032968800911490364772344635588559732167055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (132718290853033904784606345502812651283997782459921039937809435766842839194419243522655995258744376725009447492779394285519796 : Int) * 132714552025769180754938575673165416324527331756585392122068267950301176070840901600032968800911490364772344635588559732167055 = (132718290853033904784606345502812651283997782459921039937809435766842839194419243522655995258744376725009447492779394285519796 : Int) * 132714552025769180754938575673165416324527331756585392122068267950301176070840901600032968800911490364772344635588559732167055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082F03LogY ^ 2) * q11EdgeS004G022082F03LogH1)) = q11EdgeS004G022082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F03LogY ^ 2) 0 5 q11EdgeS004G022082F03LogH1 q11EdgeS004G022082F03LogH0 q11EdgeS004G022082F03LogH1_exact hBridge32
theorem q11EdgeS004G022082F03LogP0_exact : (q11EdgeS004G022082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G022082F03LogP0 := by
  have hBridge1 : q11EdgeS004G022082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G022082F03LogP1_exact : (q11EdgeS004G022082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G022082F03LogP1 := by
  have hBridge1 : q11EdgeS004G022082F03LogP1 = N3.frac (401261284429512187849) (4748005038980813229531081) := rfl
  have hBridge2 : q11EdgeS004G022082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082F03LogY = N3.frac (-20031507293) (2178991748259) := rfl
  have hInt4 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20031507293 : Int) * (-20031507293 : Int) * (4748005038980813229531081 : Int) = (401261284429512187849 : Int) * 2178991748259 * 2178991748259 := rfl
  have hBridge8 : (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) = N3.frac (401261284429512187849) (4748005038980813229531081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F03LogY ^ 2) = (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) := pow_two q11EdgeS004G022082F03LogY
  have hBridge10 : (q11EdgeS004G022082F03LogY ^ 2) = N3.frac (401261284429512187849) (4748005038980813229531081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (401261284429512187849 : Int) * (4748005038980813229531081 : Int) = (401261284429512187849 : Int) * 1 * 4748005038980813229531081 := rfl
  have hBridge15 : (q11EdgeS004G022082F03LogP0 * (q11EdgeS004G022082F03LogY ^ 2)) = N3.frac (401261284429512187849) (4748005038980813229531081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (401261284429512187849 : Int) * 4748005038980813229531081 = (401261284429512187849 : Int) * 4748005038980813229531081 := rfl
  have hBridge19 : (q11EdgeS004G022082F03LogP0 * (q11EdgeS004G022082F03LogY ^ 2)) = q11EdgeS004G022082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F03LogY ^ 2) 0 q11EdgeS004G022082F03LogP0 q11EdgeS004G022082F03LogP1 q11EdgeS004G022082F03LogP0_exact hBridge19
theorem q11EdgeS004G022082F03LogP2_exact : (q11EdgeS004G022082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G022082F03LogP2 := by
  have hBridge1 : q11EdgeS004G022082F03LogP2 = N3.frac (161010618382021880164358595742834663246801) (22543551850187193755263240522395344982223145028561) := rfl
  have hBridge2 : q11EdgeS004G022082F03LogP1 = N3.frac (401261284429512187849) (4748005038980813229531081) := rfl
  have hBridge3 : q11EdgeS004G022082F03LogY = N3.frac (-20031507293) (2178991748259) := rfl
  have hInt4 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20031507293 : Int) * (-20031507293 : Int) * (4748005038980813229531081 : Int) = (401261284429512187849 : Int) * 2178991748259 * 2178991748259 := rfl
  have hBridge8 : (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) = N3.frac (401261284429512187849) (4748005038980813229531081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F03LogY ^ 2) = (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) := pow_two q11EdgeS004G022082F03LogY
  have hBridge10 : (q11EdgeS004G022082F03LogY ^ 2) = N3.frac (401261284429512187849) (4748005038980813229531081) := hBridge9.trans hBridge8
  have hInt11 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22543551850187193755263240522395344982223145028561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (401261284429512187849 : Int) * (401261284429512187849 : Int) * (22543551850187193755263240522395344982223145028561 : Int) = (161010618382021880164358595742834663246801 : Int) * 4748005038980813229531081 * 4748005038980813229531081 := rfl
  have hBridge15 : (q11EdgeS004G022082F03LogP1 * (q11EdgeS004G022082F03LogY ^ 2)) = N3.frac (161010618382021880164358595742834663246801) (22543551850187193755263240522395344982223145028561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22543551850187193755263240522395344982223145028561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22543551850187193755263240522395344982223145028561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (161010618382021880164358595742834663246801 : Int) * 22543551850187193755263240522395344982223145028561 = (161010618382021880164358595742834663246801 : Int) * 22543551850187193755263240522395344982223145028561 := rfl
  have hBridge19 : (q11EdgeS004G022082F03LogP1 * (q11EdgeS004G022082F03LogY ^ 2)) = q11EdgeS004G022082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F03LogY ^ 2) 1 q11EdgeS004G022082F03LogP1 q11EdgeS004G022082F03LogP2 q11EdgeS004G022082F03LogP1_exact hBridge19
theorem q11EdgeS004G022082F03LogP3_exact : (q11EdgeS004G022082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G022082F03LogP3 := by
  have hBridge1 : q11EdgeS004G022082F03LogP3 = N3.frac (64607327538760125119027295401788926943413231728692647360321049) (107036897781214031088355482838236489531856695202269754572820261718382204441) := rfl
  have hBridge2 : q11EdgeS004G022082F03LogP2 = N3.frac (161010618382021880164358595742834663246801) (22543551850187193755263240522395344982223145028561) := rfl
  have hBridge3 : q11EdgeS004G022082F03LogY = N3.frac (-20031507293) (2178991748259) := rfl
  have hInt4 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20031507293 : Int) * (-20031507293 : Int) * (4748005038980813229531081 : Int) = (401261284429512187849 : Int) * 2178991748259 * 2178991748259 := rfl
  have hBridge8 : (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) = N3.frac (401261284429512187849) (4748005038980813229531081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F03LogY ^ 2) = (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) := pow_two q11EdgeS004G022082F03LogY
  have hBridge10 : (q11EdgeS004G022082F03LogY ^ 2) = N3.frac (401261284429512187849) (4748005038980813229531081) := hBridge9.trans hBridge8
  have hInt11 : (22543551850187193755263240522395344982223145028561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (107036897781214031088355482838236489531856695202269754572820261718382204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (161010618382021880164358595742834663246801 : Int) * (401261284429512187849 : Int) * (107036897781214031088355482838236489531856695202269754572820261718382204441 : Int) = (64607327538760125119027295401788926943413231728692647360321049 : Int) * 22543551850187193755263240522395344982223145028561 * 4748005038980813229531081 := rfl
  have hBridge15 : (q11EdgeS004G022082F03LogP2 * (q11EdgeS004G022082F03LogY ^ 2)) = N3.frac (64607327538760125119027295401788926943413231728692647360321049) (107036897781214031088355482838236489531856695202269754572820261718382204441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (107036897781214031088355482838236489531856695202269754572820261718382204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (107036897781214031088355482838236489531856695202269754572820261718382204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64607327538760125119027295401788926943413231728692647360321049 : Int) * 107036897781214031088355482838236489531856695202269754572820261718382204441 = (64607327538760125119027295401788926943413231728692647360321049 : Int) * 107036897781214031088355482838236489531856695202269754572820261718382204441 := rfl
  have hBridge19 : (q11EdgeS004G022082F03LogP2 * (q11EdgeS004G022082F03LogY ^ 2)) = q11EdgeS004G022082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F03LogY ^ 2) 2 q11EdgeS004G022082F03LogP2 q11EdgeS004G022082F03LogP3 q11EdgeS004G022082F03LogP2_exact hBridge19
theorem q11EdgeS004G022082F03LogP4_exact : (q11EdgeS004G022082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G022082F03LogP4 := by
  have hBridge1 : q11EdgeS004G022082F03LogP4 = N3.frac (25924419231761082175511355072643515909067768226012192700648038130178244387036733601) (508211730022078446755581187733290645599549584458985760430449132163679223956333469765575489505730721) := rfl
  have hBridge2 : q11EdgeS004G022082F03LogP3 = N3.frac (64607327538760125119027295401788926943413231728692647360321049) (107036897781214031088355482838236489531856695202269754572820261718382204441) := rfl
  have hBridge3 : q11EdgeS004G022082F03LogY = N3.frac (-20031507293) (2178991748259) := rfl
  have hInt4 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20031507293 : Int) * (-20031507293 : Int) * (4748005038980813229531081 : Int) = (401261284429512187849 : Int) * 2178991748259 * 2178991748259 := rfl
  have hBridge8 : (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) = N3.frac (401261284429512187849) (4748005038980813229531081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F03LogY ^ 2) = (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) := pow_two q11EdgeS004G022082F03LogY
  have hBridge10 : (q11EdgeS004G022082F03LogY ^ 2) = N3.frac (401261284429512187849) (4748005038980813229531081) := hBridge9.trans hBridge8
  have hInt11 : (107036897781214031088355482838236489531856695202269754572820261718382204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (508211730022078446755581187733290645599549584458985760430449132163679223956333469765575489505730721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64607327538760125119027295401788926943413231728692647360321049 : Int) * (401261284429512187849 : Int) * (508211730022078446755581187733290645599549584458985760430449132163679223956333469765575489505730721 : Int) = (25924419231761082175511355072643515909067768226012192700648038130178244387036733601 : Int) * 107036897781214031088355482838236489531856695202269754572820261718382204441 * 4748005038980813229531081 := rfl
  have hBridge15 : (q11EdgeS004G022082F03LogP3 * (q11EdgeS004G022082F03LogY ^ 2)) = N3.frac (25924419231761082175511355072643515909067768226012192700648038130178244387036733601) (508211730022078446755581187733290645599549584458985760430449132163679223956333469765575489505730721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (508211730022078446755581187733290645599549584458985760430449132163679223956333469765575489505730721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (508211730022078446755581187733290645599549584458985760430449132163679223956333469765575489505730721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25924419231761082175511355072643515909067768226012192700648038130178244387036733601 : Int) * 508211730022078446755581187733290645599549584458985760430449132163679223956333469765575489505730721 = (25924419231761082175511355072643515909067768226012192700648038130178244387036733601 : Int) * 508211730022078446755581187733290645599549584458985760430449132163679223956333469765575489505730721 := rfl
  have hBridge19 : (q11EdgeS004G022082F03LogP3 * (q11EdgeS004G022082F03LogY ^ 2)) = q11EdgeS004G022082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F03LogY ^ 2) 3 q11EdgeS004G022082F03LogP3 q11EdgeS004G022082F03LogP4 q11EdgeS004G022082F03LogP3_exact hBridge19
theorem q11EdgeS004G022082F03LogP5_exact : (q11EdgeS004G022082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G022082F03LogP5 := by
  have hBridge1 : q11EdgeS004G022082F03LogP5 = N3.frac (10402465759025599437923593887484609195540760767531389911479601811601408269010585498921155066896082214249) (2412991855013985104635246830421189387718678759210643493128513962732748655833470938182417614562027097541315357010701086039401) := rfl
  have hBridge2 : q11EdgeS004G022082F03LogP4 = N3.frac (25924419231761082175511355072643515909067768226012192700648038130178244387036733601) (508211730022078446755581187733290645599549584458985760430449132163679223956333469765575489505730721) := rfl
  have hBridge3 : q11EdgeS004G022082F03LogY = N3.frac (-20031507293) (2178991748259) := rfl
  have hInt4 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20031507293 : Int) * (-20031507293 : Int) * (4748005038980813229531081 : Int) = (401261284429512187849 : Int) * 2178991748259 * 2178991748259 := rfl
  have hBridge8 : (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) = N3.frac (401261284429512187849) (4748005038980813229531081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F03LogY ^ 2) = (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) := pow_two q11EdgeS004G022082F03LogY
  have hBridge10 : (q11EdgeS004G022082F03LogY ^ 2) = N3.frac (401261284429512187849) (4748005038980813229531081) := hBridge9.trans hBridge8
  have hInt11 : (508211730022078446755581187733290645599549584458985760430449132163679223956333469765575489505730721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2412991855013985104635246830421189387718678759210643493128513962732748655833470938182417614562027097541315357010701086039401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25924419231761082175511355072643515909067768226012192700648038130178244387036733601 : Int) * (401261284429512187849 : Int) * (2412991855013985104635246830421189387718678759210643493128513962732748655833470938182417614562027097541315357010701086039401 : Int) = (10402465759025599437923593887484609195540760767531389911479601811601408269010585498921155066896082214249 : Int) * 508211730022078446755581187733290645599549584458985760430449132163679223956333469765575489505730721 * 4748005038980813229531081 := rfl
  have hBridge15 : (q11EdgeS004G022082F03LogP4 * (q11EdgeS004G022082F03LogY ^ 2)) = N3.frac (10402465759025599437923593887484609195540760767531389911479601811601408269010585498921155066896082214249) (2412991855013985104635246830421189387718678759210643493128513962732748655833470938182417614562027097541315357010701086039401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2412991855013985104635246830421189387718678759210643493128513962732748655833470938182417614562027097541315357010701086039401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2412991855013985104635246830421189387718678759210643493128513962732748655833470938182417614562027097541315357010701086039401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10402465759025599437923593887484609195540760767531389911479601811601408269010585498921155066896082214249 : Int) * 2412991855013985104635246830421189387718678759210643493128513962732748655833470938182417614562027097541315357010701086039401 = (10402465759025599437923593887484609195540760767531389911479601811601408269010585498921155066896082214249 : Int) * 2412991855013985104635246830421189387718678759210643493128513962732748655833470938182417614562027097541315357010701086039401 := rfl
  have hBridge19 : (q11EdgeS004G022082F03LogP4 * (q11EdgeS004G022082F03LogY ^ 2)) = q11EdgeS004G022082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F03LogY ^ 2) 4 q11EdgeS004G022082F03LogP4 q11EdgeS004G022082F03LogP5 q11EdgeS004G022082F03LogP4_exact hBridge19
theorem q11EdgeS004G022082F03LogP6_exact : (q11EdgeS004G022082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G022082F03LogP6 := by
  have hBridge1 : q11EdgeS004G022082F03LogP6 = N3.frac (4174106771700632446514293210167893288351370374807927038105263126395397393067669722841099821087926385791845061084664352460401) (11456897486626061171413569801201220409152635790771530147250231046291999714218725300532212603005498813504598475717788765633440235370949859510720122481) := rfl
  have hBridge2 : q11EdgeS004G022082F03LogP5 = N3.frac (10402465759025599437923593887484609195540760767531389911479601811601408269010585498921155066896082214249) (2412991855013985104635246830421189387718678759210643493128513962732748655833470938182417614562027097541315357010701086039401) := rfl
  have hBridge3 : q11EdgeS004G022082F03LogY = N3.frac (-20031507293) (2178991748259) := rfl
  have hInt4 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20031507293 : Int) * (-20031507293 : Int) * (4748005038980813229531081 : Int) = (401261284429512187849 : Int) * 2178991748259 * 2178991748259 := rfl
  have hBridge8 : (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) = N3.frac (401261284429512187849) (4748005038980813229531081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F03LogY ^ 2) = (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) := pow_two q11EdgeS004G022082F03LogY
  have hBridge10 : (q11EdgeS004G022082F03LogY ^ 2) = N3.frac (401261284429512187849) (4748005038980813229531081) := hBridge9.trans hBridge8
  have hInt11 : (2412991855013985104635246830421189387718678759210643493128513962732748655833470938182417614562027097541315357010701086039401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11456897486626061171413569801201220409152635790771530147250231046291999714218725300532212603005498813504598475717788765633440235370949859510720122481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10402465759025599437923593887484609195540760767531389911479601811601408269010585498921155066896082214249 : Int) * (401261284429512187849 : Int) * (11456897486626061171413569801201220409152635790771530147250231046291999714218725300532212603005498813504598475717788765633440235370949859510720122481 : Int) = (4174106771700632446514293210167893288351370374807927038105263126395397393067669722841099821087926385791845061084664352460401 : Int) * 2412991855013985104635246830421189387718678759210643493128513962732748655833470938182417614562027097541315357010701086039401 * 4748005038980813229531081 := rfl
  have hBridge15 : (q11EdgeS004G022082F03LogP5 * (q11EdgeS004G022082F03LogY ^ 2)) = N3.frac (4174106771700632446514293210167893288351370374807927038105263126395397393067669722841099821087926385791845061084664352460401) (11456897486626061171413569801201220409152635790771530147250231046291999714218725300532212603005498813504598475717788765633440235370949859510720122481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11456897486626061171413569801201220409152635790771530147250231046291999714218725300532212603005498813504598475717788765633440235370949859510720122481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11456897486626061171413569801201220409152635790771530147250231046291999714218725300532212603005498813504598475717788765633440235370949859510720122481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4174106771700632446514293210167893288351370374807927038105263126395397393067669722841099821087926385791845061084664352460401 : Int) * 11456897486626061171413569801201220409152635790771530147250231046291999714218725300532212603005498813504598475717788765633440235370949859510720122481 = (4174106771700632446514293210167893288351370374807927038105263126395397393067669722841099821087926385791845061084664352460401 : Int) * 11456897486626061171413569801201220409152635790771530147250231046291999714218725300532212603005498813504598475717788765633440235370949859510720122481 := rfl
  have hBridge19 : (q11EdgeS004G022082F03LogP5 * (q11EdgeS004G022082F03LogY ^ 2)) = q11EdgeS004G022082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F03LogY ^ 2) 5 q11EdgeS004G022082F03LogP5 q11EdgeS004G022082F03LogP6 q11EdgeS004G022082F03LogP5_exact hBridge19
def q11EdgeS004G022082F03LogPositive : QI := ⟨((1895200348571 : Rat) / 549755813888), ((473800087143 : Rat) / 137438953472)⟩
theorem q11EdgeS004G022082F03LogPositive_exact : logPos q11EdgeS004G022082F03LogArgument q11EdgeS004G022082F03LogK = q11EdgeS004G022082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G022082F03LogArgument q11EdgeS004G022082F03LogK q11EdgeS004G022082F03LogDown q11EdgeS004G022082F03LogUp q11EdgeS004G022082F03LogY q11EdgeS004G022082F03LogH0 q11EdgeS004G022082F03LogP6 q11EdgeS004G022082F03LogPositive
    q11EdgeS004G022082F03LogDown_exact q11EdgeS004G022082F03LogUp_exact q11EdgeS004G022082F03LogY_exact q11EdgeS004G022082F03LogH0_exact q11EdgeS004G022082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F03LogDown = N3.frac (1079480120483) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G022082F03LogUp = N3.frac (269870030121) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G022082F03LogY = N3.frac (-20031507293) (2178991748259) := rfl
  have hBridge7 : q11EdgeS004G022082F03LogH0 = N3.frac (132718290853033904784606345502812651283997782459921039937809435766842839194419243522655995258744376725009447492779394285519796) (132714552025769180754938575673165416324527331756585392122068267950301176070840901600032968800911490364772344635588559732167055) := rfl
  have hBridge8 : q11EdgeS004G022082F03LogP6 = N3.frac (4174106771700632446514293210167893288351370374807927038105263126395397393067669722841099821087926385791845061084664352460401) (11456897486626061171413569801201220409152635790771530147250231046291999714218725300532212603005498813504598475717788765633440235370949859510720122481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1079480120483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1079480120482 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G022082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2178991748259 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2178991748258 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-20031507293 : Int) * 1 < (0 : Int) * 2178991748259 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20031507292 rfl
  have hBridge16 : q11EdgeS004G022082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G022082F03LogY) = N3.frac (20031507293) (2178991748259) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-20031507293) (2178991748259))
  have hInt18 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (132714552025769180754938575673165416324527331756585392122068267950301176070840901600032968800911490364772344635588559732167055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (289183913738040797192405784454230078309479388726110493016286581115974818172185392609699629059536131302656524864035576040214539973093407245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-20031507293 : Int) * (132718290853033904784606345502812651283997782459921039937809435766842839194419243522655995258744376725009447492779394285519796 : Int) * (289183913738040797192405784454230078309479388726110493016286581115974818172185392609699629059536131302656524864035576040214539973093407245 : Int) = (-2658547411137043854869109604073669376208067393541735791718373979007727380907835321523626579755711404389766202945511001470512317869872228 : Int) * 2178991748259 * 132714552025769180754938575673165416324527331756585392122068267950301176070840901600032968800911490364772344635588559732167055 := rfl
  have hBridge22 : (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogH0) = N3.frac (-2658547411137043854869109604073669376208067393541735791718373979007727380907835321523626579755711404389766202945511001470512317869872228) (289183913738040797192405784454230078309479388726110493016286581115974818172185392609699629059536131302656524864035576040214539973093407245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (289183913738040797192405784454230078309479388726110493016286581115974818172185392609699629059536131302656524864035576040214539973093407245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (289183913738040797192405784454230078309479388726110493016286581115974818172185392609699629059536131302656524864035576040214539973093407245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2658547411137043854869109604073669376208067393541735791718373979007727380907835321523626579755711404389766202945511001470512317869872228 : Int) * (289183913738040797192405784454230078309479388726110493016286581115974818172185392609699629059536131302656524864035576040214539973093407245 : Int) = (-5317094822274087709738219208147338752416134787083471583436747958015454761815670643047253159511422808779532405891022002941024635739744456 : Int) * 1 * 289183913738040797192405784454230078309479388726110493016286581115974818172185392609699629059536131302656524864035576040214539973093407245 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogH0)) = N3.frac (-5317094822274087709738219208147338752416134787083471583436747958015454761815670643047253159511422808779532405891022002941024635739744456) (289183913738040797192405784454230078309479388726110493016286581115974818172185392609699629059536131302656524864035576040214539973093407245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11456897486626061171413569801201220409152635790771530147250231046291999714218725300532212603005498813504598475717788765633440235370949859510720122481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24964485084007464103289531935435574337583893146511151414001304649101483216690588622921161122968424977428735231340131102333279556023538483756694478036924798510579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20031507293 : Int) * (4174106771700632446514293210167893288351370374807927038105263126395397393067669722841099821087926385791845061084664352460401 : Int) * (24964485084007464103289531935435574337583893146511151414001304649101483216690588622921161122968424977428735231340131102333279556023538483756694478036924798510579 : Int) = (83613650239081904865063496868218536160056227609509133938017467218073383680868213695606779746263792591236475921043484466767645125204493 : Int) * 2178991748259 * 11456897486626061171413569801201220409152635790771530147250231046291999714218725300532212603005498813504598475717788765633440235370949859510720122481 := rfl
  have hBridge32 : ((-q11EdgeS004G022082F03LogY) * q11EdgeS004G022082F03LogP6) = N3.frac (83613650239081904865063496868218536160056227609509133938017467218073383680868213695606779746263792591236475921043484466767645125204493) (24964485084007464103289531935435574337583893146511151414001304649101483216690588622921161122968424977428735231340131102333279556023538483756694478036924798510579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2178991748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-20031507293 : Int) * (-20031507293 : Int) * (4748005038980813229531081 : Int) = (401261284429512187849 : Int) * 2178991748259 * 2178991748259 := rfl
  have hBridge37 : (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) = N3.frac (401261284429512187849) (4748005038980813229531081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G022082F03LogY ^ 2) = (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogY) := pow_two q11EdgeS004G022082F03LogY
  have hBridge39 : (q11EdgeS004G022082F03LogY ^ 2) = N3.frac (401261284429512187849) (4748005038980813229531081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4748005038980813229531081 - (401261284429512187849 : Int) * 1) * (4748005038980813229531081 : Int) = (4747603777696383717343232 : Int) * 1 * 4748005038980813229531081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G022082F03LogY ^ 2)) = N3.frac (4747603777696383717343232) (4748005038980813229531081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24964485084007464103289531935435574337583893146511151414001304649101483216690588622921161122968424977428735231340131102333279556023538483756694478036924798510579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4748005038980813229531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (24962375296577229930463965194875936848392209115197891390140913539113517625907022437541485895783185262812244655852662189987030404942348004900071786809320473100288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4747603777696383717343232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (83613650239081904865063496868218536160056227609509133938017467218073383680868213695606779746263792591236475921043484466767645125204493 : Int) * 4748005038980813229531081 * (24962375296577229930463965194875936848392209115197891390140913539113517625907022437541485895783185262812244655852662189987030404942348004900071786809320473100288 : Int) = (83613650239081904865063496868218536160056227609509133938017467218073383680868213695606779746263792591236475921043484466767645125204493 : Int) * 24964485084007464103289531935435574337583893146511151414001304649101483216690588622921161122968424977428735231340131102333279556023538483756694478036924798510579 * (4747603777696383717343232 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G022082F03LogY) * q11EdgeS004G022082F03LogP6) / ((1 : Rat) - (q11EdgeS004G022082F03LogY ^ 2))) = N3.frac (83613650239081904865063496868218536160056227609509133938017467218073383680868213695606779746263792591236475921043484466767645125204493) (24962375296577229930463965194875936848392209115197891390140913539113517625907022437541485895783185262812244655852662189987030404942348004900071786809320473100288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24962375296577229930463965194875936848392209115197891390140913539113517625907022437541485895783185262812244655852662189987030404942348004900071786809320473100288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12481187648288614965231982597437968424196104557598945695070456769556758812953511218770742947891592631406122327926331094993515202471174002450035893404660236550144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (83613650239081904865063496868218536160056227609509133938017467218073383680868213695606779746263792591236475921043484466767645125204493 : Int) * (12481187648288614965231982597437968424196104557598945695070456769556758812953511218770742947891592631406122327926331094993515202471174002450035893404660236550144 : Int) = (83613650239081904865063496868218536160056227609509133938017467218073383680868213695606779746263792591236475921043484466767645125204493 : Int) * 1 * 24962375296577229930463965194875936848392209115197891390140913539113517625907022437541485895783185262812244655852662189987030404942348004900071786809320473100288 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G022082F03LogY) * q11EdgeS004G022082F03LogP6) / ((1 : Rat) - (q11EdgeS004G022082F03LogY ^ 2)))) = N3.frac (83613650239081904865063496868218536160056227609509133938017467218073383680868213695606779746263792591236475921043484466767645125204493) (12481187648288614965231982597437968424196104557598945695070456769556758812953511218770742947891592631406122327926331094993515202471174002450035893404660236550144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G022082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G022082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G022082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G022082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((269870030121 : Int) * 1099511627776 - (1079480120483 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G022082F03LogUp - q11EdgeS004G022082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079480120483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1079480120483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1079480120483 : Int) = (1 : Int) * 1099511627776 * (1079480120483 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G022082F03LogUp - q11EdgeS004G022082F03LogDown) / q11EdgeS004G022082F03LogDown) = N3.frac (1) (1079480120483) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (289183913738040797192405784454230078309479388726110493016286581115974818172185392609699629059536131302656524864035576040214539973093407245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12481187648288614965231982597437968424196104557598945695070456769556758812953511218770742947891592631406122327926331094993515202471174002450035893404660236550144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (686465320655873823087759042859088263330785750667942013228875122325621734712443117032390862134037594727336728035948210224643336135914570134751974137256313010257920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5317094822274087709738219208147338752416134787083471583436747958015454761815670643047253159511422808779532405891022002941024635739744456 : Int) * 12481187648288614965231982597437968424196104557598945695070456769556758812953511218770742947891592631406122327926331094993515202471174002450035893404660236550144 - (83613650239081904865063496868218536160056227609509133938017467218073383680868213695606779746263792591236475921043484466767645125204493 : Int) * 289183913738040797192405784454230078309479388726110493016286581115974818172185392609699629059536131302656524864035576040214539973093407245) * (686465320655873823087759042859088263330785750667942013228875122325621734712443117032390862134037594727336728035948210224643336135914570134751974137256313010257920 : Int) = (-12621729732299170398892069536743039397199076723599877028153469579017019896747285355122329418852180962562058321614890442204728885488027107421084856557305346808011 : Int) * 289183913738040797192405784454230078309479388726110493016286581115974818172185392609699629059536131302656524864035576040214539973093407245 * 12481187648288614965231982597437968424196104557598945695070456769556758812953511218770742947891592631406122327926331094993515202471174002450035893404660236550144 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082F03LogY) * q11EdgeS004G022082F03LogP6) / ((1 : Rat) - (q11EdgeS004G022082F03LogY ^ 2))))) = N3.frac (-12621729732299170398892069536743039397199076723599877028153469579017019896747285355122329418852180962562058321614890442204728885488027107421084856557305346808011) (686465320655873823087759042859088263330785750667942013228875122325621734712443117032390862134037594727336728035948210224643336135914570134751974137256313010257920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G022082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (686465320655873823087759042859088263330785750667942013228875122325621734712443117032390862134037594727336728035948210224643336135914570134751974137256313010257920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (13093286908261753522639447076017155901542391789778557076051237532150683111428129521034066431694747824236616669386829571240298006742755320258178217644811878400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12621729732299170398892069536743039397199076723599877028153469579017019896747285355122329418852180962562058321614890442204728885488027107421084856557305346808011 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 686465320655873823087759042859088263330785750667942013228875122325621734712443117032390862134037594727336728035948210224643336135914570134751974137256313010257920) * (13093286908261753522639447076017155901542391789778557076051237532150683111428129521034066431694747824236616669386829571240298006742755320258178217644811878400000000000000000000 : Int) = (45137134134134091683198361245852805597139709172841753925989360496178887442852267006001136736766867515149209994442984999013438076451201583807292465376179387448649781859500285089 : Int) * 686465320655873823087759042859088263330785750667942013228875122325621734712443117032390862134037594727336728035948210224643336135914570134751974137256313010257920 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082F03LogY) * q11EdgeS004G022082F03LogP6) / ((1 : Rat) - (q11EdgeS004G022082F03LogY ^ 2))))) + ((q11EdgeS004G022082F03LogK : Rat) * L2.lo)) = N3.frac (45137134134134091683198361245852805597139709172841753925989360496178887442852267006001136736766867515149209994442984999013438076451201583807292465376179387448649781859500285089) (13093286908261753522639447076017155901542391789778557076051237532150683111428129521034066431694747824236616669386829571240298006742755320258178217644811878400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (289183913738040797192405784454230078309479388726110493016286581115974818172185392609699629059536131302656524864035576040214539973093407245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12481187648288614965231982597437968424196104557598945695070456769556758812953511218770742947891592631406122327926331094993515202471174002450035893404660236550144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (228821773551957941029253014286362754443595250222647337742958374108540578237481039010796954044679198242445576011982736741547778711971523378250658045752104336752640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5317094822274087709738219208147338752416134787083471583436747958015454761815670643047253159511422808779532405891022002941024635739744456 : Int) * 12481187648288614965231982597437968424196104557598945695070456769556758812953511218770742947891592631406122327926331094993515202471174002450035893404660236550144 + (83613650239081904865063496868218536160056227609509133938017467218073383680868213695606779746263792591236475921043484466767645125204493 : Int) * 289183913738040797192405784454230078309479388726110493016286581115974818172185392609699629059536131302656524864035576040214539973093407245) * (228821773551957941029253014286362754443595250222647337742958374108540578237481039010796954044679198242445576011982736741547778711971523378250658045752104336752640 : Int) = (-4207243244099723466297353446413837699396513855538407174704830657610660950247517391066978476926658689019517268289706117729181283158558597545931170705447191437927 : Int) * 289183913738040797192405784454230078309479388726110493016286581115974818172185392609699629059536131302656524864035576040214539973093407245 * 12481187648288614965231982597437968424196104557598945695070456769556758812953511218770742947891592631406122327926331094993515202471174002450035893404660236550144 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082F03LogY) * q11EdgeS004G022082F03LogP6) / ((1 : Rat) - (q11EdgeS004G022082F03LogY ^ 2))))) = N3.frac (-4207243244099723466297353446413837699396513855538407174704830657610660950247517391066978476926658689019517268289706117729181283158558597545931170705447191437927) (228821773551957941029253014286362754443595250222647337742958374108540578237481039010796954044679198242445576011982736741547778711971523378250658045752104336752640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (228821773551957941029253014286362754443595250222647337742958374108540578237481039010796954044679198242445576011982736741547778711971523378250658045752104336752640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1079480120483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (228821773551957941029253014286362754443595250222647337742958374108540578237481039010796954044679198242445576011982736741547778711971523378250658045752104336752640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4207243244099723466297353446413837699396513855538407174704830657610660950247517391066978476926658689019517268289706117729181283158558597545931170705447191437927 : Int) * 1079480120483 + (1 : Int) * 228821773551957941029253014286362754443595250222647337742958374108540578237481039010796954044679198242445576011982736741547778711971523378250658045752104336752640) * (228821773551957941029253014286362754443595250222647337742958374108540578237481039010796954044679198242445576011982736741547778711971523378250658045752104336752640 : Int) = (-4207243243887749415816855042564425182909321382757823419378585850137613524326363167756628352876298369157067959126993089084992500963658522024545203077417843679847 : Int) * 228821773551957941029253014286362754443595250222647337742958374108540578237481039010796954044679198242445576011982736741547778711971523378250658045752104336752640 * 1079480120483 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082F03LogY) * q11EdgeS004G022082F03LogP6) / ((1 : Rat) - (q11EdgeS004G022082F03LogY ^ 2))))) + ((q11EdgeS004G022082F03LogUp - q11EdgeS004G022082F03LogDown) / q11EdgeS004G022082F03LogDown)) = N3.frac (-4207243243887749415816855042564425182909321382757823419378585850137613524326363167756628352876298369157067959126993089084992500963658522024545203077417843679847) (228821773551957941029253014286362754443595250222647337742958374108540578237481039010796954044679198242445576011982736741547778711971523378250658045752104336752640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G022082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (228821773551957941029253014286362754443595250222647337742958374108540578237481039010796954044679198242445576011982736741547778711971523378250658045752104336752640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4364428969420584507546482358672385300514130596592852358683745844050227703809376507011355477231582608078872223128943190413432668914251773419392739214937292800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4207243243887749415816855042564425182909321382757823419378585850137613524326363167756628352876298369157067959126993089084992500963658522024545203077417843679847 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 228821773551957941029253014286362754443595250222647337742958374108540578237481039010796954044679198242445576011982736741547778711971523378250658045752104336752640) * (4364428969420584507546482358672385300514130596592852358683745844050227703809376507011355477231582608078872223128943190413432668914251773419392739214937292800000000000000000000 : Int) = (15045711378048740311908366350166935647679826686037111894744762575556485133830550561699631695927863089361239812924426212723173632592656136764440162256363287195269263927724521077 : Int) * 228821773551957941029253014286362754443595250222647337742958374108540578237481039010796954044679198242445576011982736741547778711971523378250658045752104336752640 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082F03LogY) * q11EdgeS004G022082F03LogP6) / ((1 : Rat) - (q11EdgeS004G022082F03LogY ^ 2))))) + ((q11EdgeS004G022082F03LogUp - q11EdgeS004G022082F03LogDown) / q11EdgeS004G022082F03LogDown)) + ((q11EdgeS004G022082F03LogK : Rat) * L2.hi)) = N3.frac (15045711378048740311908366350166935647679826686037111894744762575556485133830550561699631695927863089361239812924426212723173632592656136764440162256363287195269263927724521077) (4364428969420584507546482358672385300514130596592852358683745844050227703809376507011355477231582608078872223128943190413432668914251773419392739214937292800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (13093286908261753522639447076017155901542391789778557076051237532150683111428129521034066431694747824236616669386829571240298006742755320258178217644811878400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3790400697142 : Int) * 13093286908261753522639447076017155901542391789778557076051237532150683111428129521034066431694747824236616669386829571240298006742755320258178217644811878400000000000000000000 ≤ (45137134134134091683198361245852805597139709172841753925989360496178887442852267006001136736766867515149209994442984999013438076451201583807292465376179387448649781859500285089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9855119220719406478452413449183969275735539955952536035134656226474468303491858521978851479884712903197414187248535175466204278537230517289169242640973732886474588142451032064 rfl
  have hInt115 : (45137134134134091683198361245852805597139709172841753925989360496178887442852267006001136736766867515149209994442984999013438076451201583807292465376179387448649781859500285089 : Int) * 1099511627776 < ((3790400697142 : Int)+1) * 13093286908261753522639447076017155901542391789778557076051237532150683111428129521034066431694747824236616669386829571240298006742755320258178217644811878400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3238167687542347044187033626833186625806851833826021040916581305676214807936270999055214951810034921039202482138294395774093728205524802969008975003838145513525411857548967935 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082F03LogY) * q11EdgeS004G022082F03LogP6) / ((1 : Rat) - (q11EdgeS004G022082F03LogY ^ 2))))) + ((q11EdgeS004G022082F03LogK : Rat) * L2.lo))) = N3.frac (3790400697142) 1099511627776 := root129_rdn_cert (3790400697142 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4364428969420584507546482358672385300514130596592852358683745844050227703809376507011355477231582608078872223128943190413432668914251773419392739214937292800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3790400697144 : Int)-1) * 4364428969420584507546482358672385300514130596592852358683745844050227703809376507011355477231582608078872223128943190413432668914251773419392739214937292800000000000000000000 < (15045711378048740311908366350166935647679826686037111894744762575556485133830550561699631695927863089361239812924426212723173632592656136764440162256363287195269263927724521077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3366028833945765835831208302820907594134509250923342350145111304221025296625138853346034737493516312869070298141699804363289220214965039832845769927571477393747385082290634751 rfl
  have hInt119 : (15045711378048740311908366350166935647679826686037111894744762575556485133830550561699631695927863089361239812924426212723173632592656136764440162256363287195269263927724521077 : Int) * 1099511627776 ≤ (3790400697144 : Int) * 4364428969420584507546482358672385300514130596592852358683745844050227703809376507011355477231582608078872223128943190413432668914251773419392739214937292800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 998400135474818671715274055851477706379621345669510008538634539829202407184237653665320739738066295209801924987243386050143448699286733586546969287365815406252614917709365248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082F03LogY) * q11EdgeS004G022082F03LogP6) / ((1 : Rat) - (q11EdgeS004G022082F03LogY ^ 2))))) + ((q11EdgeS004G022082F03LogUp - q11EdgeS004G022082F03LogDown) / q11EdgeS004G022082F03LogDown)) + ((q11EdgeS004G022082F03LogK : Rat) * L2.hi))) = N3.frac (3790400697144) 1099511627776 := root129_rup_cert (3790400697144 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G022082F03LogPositive.lo = N3.frac (1895200348571) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G022082F03LogPositive.hi = N3.frac (473800087143) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3790400697142 : Int) * 549755813888 = (1895200348571 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082F03LogY) * q11EdgeS004G022082F03LogP6) / ((1 : Rat) - (q11EdgeS004G022082F03LogY ^ 2))))) + ((q11EdgeS004G022082F03LogK : Rat) * L2.lo))) = q11EdgeS004G022082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3790400697144 : Int) * 137438953472 = (473800087143 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G022082F03LogY * q11EdgeS004G022082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082F03LogY) * q11EdgeS004G022082F03LogP6) / ((1 : Rat) - (q11EdgeS004G022082F03LogY ^ 2))))) + ((q11EdgeS004G022082F03LogUp - q11EdgeS004G022082F03LogDown) / q11EdgeS004G022082F03LogDown)) + ((q11EdgeS004G022082F03LogK : Rat) * L2.hi))) = q11EdgeS004G022082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G022082F03LogValue : QI := ⟨((1895200348571 : Rat) / 549755813888), ((473800087143 : Rat) / 137438953472)⟩
theorem q11EdgeS004G022082F03LogValue_exact : logI q11EdgeS004G022082F03LogArgument = q11EdgeS004G022082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G022082F03LogArgument q11EdgeS004G022082F03LogK q11EdgeS004G022082F03LogPositive q11EdgeS004G022082F03LogValue q11EdgeS004G022082F03LogK_exact q11EdgeS004G022082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F03LogArgument = N3.frac (1061956286393504490495777008869037597731796361) (33801956577382884354898591649445684025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33801956577382884354898591649445684025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33801956577382884354898591649445684024999999 rfl
  have hInt7 : (0 : Int) * 33801956577382884354898591649445684025000000 < (1061956286393504490495777008869037597731796361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061956286393504490495777008869037597731796360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G022082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082F03LogPositive.lo = N3.frac (1895200348571) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G022082F03LogPositive.hi = N3.frac (473800087143) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G022082F03LogValue.lo = N3.frac (1895200348571) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G022082F03LogValue.hi = N3.frac (473800087143) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1895200348571 : Int) * 549755813888 = (1895200348571 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G022082F03LogPositive.lo = q11EdgeS004G022082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (473800087143 : Int) * 137438953472 = (473800087143 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G022082F03LogPositive.hi = q11EdgeS004G022082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G022082F03AtanMagnitude : Rat := ((10752850997981529199423 : Rat) / 1539915045650000000000)
def q11EdgeS004G022082F03AtanReduced : Rat := ((1539915045650000000000 : Rat) / 10752850997981529199423)
def q11EdgeS004G022082F03AtanRatio : Rat := ((-4593190815381529199423 : Rat) / 44551319037576116797692)
def q11EdgeS004G022082F03AtanDown : Rat := ((-113358410463 : Rat) / 1099511627776)
def q11EdgeS004G022082F03AtanUp : Rat := ((-56679205231 : Rat) / 549755813888)
def q11EdgeS004G022082F03AtanIndex : Nat := 1
theorem q11EdgeS004G022082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G022082F03AtanArgument = q11EdgeS004G022082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G022082F03AtanArgument = N3.frac (10752850997981529199423) (1539915045650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1539915045650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1539915045649999999999 rfl
  have hInt5 : (0 : Int) * 1539915045650000000000 ≤ (10752850997981529199423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10752850997981529199423 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G022082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G022082F03AtanMagnitude = N3.frac (10752850997981529199423) (1539915045650000000000) := rfl
  have hInt8 : (1539915045650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1539915045650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10752850997981529199423 : Int) * 1539915045650000000000 = (10752850997981529199423 : Int) * 1539915045650000000000 := rfl
  have hBridge11 : q11EdgeS004G022082F03AtanArgument = q11EdgeS004G022082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G022082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G022082F03AtanMagnitude = q11EdgeS004G022082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G022082F03AtanMagnitude = N3.frac (10752850997981529199423) (1539915045650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1539915045650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1539915045649999999999 rfl
  have hInt5 : (1 : Int) * 1539915045650000000000 < (10752850997981529199423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9212935952331529199422 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G022082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1539915045650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10752850997981529199423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10752850997981529199423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1539915045650000000000 * (10752850997981529199423 : Int) = (1539915045650000000000 : Int) * 1 * (10752850997981529199423 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G022082F03AtanMagnitude) = N3.frac (1539915045650000000000) (10752850997981529199423) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G022082F03AtanReduced = N3.frac (1539915045650000000000) (10752850997981529199423) := rfl
  have hInt14 : (10752850997981529199423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10752850997981529199423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1539915045650000000000 : Int) * 10752850997981529199423 = (1539915045650000000000 : Int) * 10752850997981529199423 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G022082F03AtanMagnitude) = q11EdgeS004G022082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G022082F03AtanIndex_exact : atIdx q11EdgeS004G022082F03AtanReduced = q11EdgeS004G022082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G022082F03AtanReduced = N3.frac (1539915045650000000000) (10752850997981529199423) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (10752850997981529199423 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10752850997981529199422 rfl
  have hInt12 : (1 : Int) * 10752850997981529199423 ≤ (1539915045650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1566469367218470800577 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (10752850997981529199423 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10752850997981529199422 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1539915045650000000000 : Int) * 8 < (3 : Int) * 10752850997981529199423 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19939232628744587598268 rfl
  have hBridge25 : q11EdgeS004G022082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G022082F03AtanIndex]
theorem q11EdgeS004G022082F03AtanRatio_exact : (q11EdgeS004G022082F03AtanReduced - (q11EdgeS004G022082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G022082F03AtanReduced * ((q11EdgeS004G022082F03AtanIndex : Rat) / 4)) = q11EdgeS004G022082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G022082F03AtanReduced = N3.frac (1539915045650000000000) (10752850997981529199423) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G022082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G022082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G022082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G022082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10752850997981529199423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43011403991926116797692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1539915045650000000000 : Int) * 4 - (1 : Int) * 10752850997981529199423) * (43011403991926116797692 : Int) = (-4593190815381529199423 : Int) * 10752850997981529199423 * 4 := rfl
  have hBridge16 : (q11EdgeS004G022082F03AtanReduced - ((q11EdgeS004G022082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4593190815381529199423) (43011403991926116797692) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10752850997981529199423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10752850997981529199423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1539915045650000000000 : Int) * (1 : Int) * (10752850997981529199423 : Int) = (384978761412500000000 : Int) * 10752850997981529199423 * 4 := rfl
  have hBridge22 : (q11EdgeS004G022082F03AtanReduced * ((q11EdgeS004G022082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (384978761412500000000) (10752850997981529199423) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10752850997981529199423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10752850997981529199423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 10752850997981529199423 + (384978761412500000000 : Int) * 1) * (10752850997981529199423 : Int) = (11137829759394029199423 : Int) * 1 * 10752850997981529199423 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G022082F03AtanReduced * ((q11EdgeS004G022082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11137829759394029199423) (10752850997981529199423) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (43011403991926116797692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10752850997981529199423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44551319037576116797692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11137829759394029199423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4593190815381529199423 : Int) * 10752850997981529199423 * (44551319037576116797692 : Int) = (-4593190815381529199423 : Int) * 43011403991926116797692 * (11137829759394029199423 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G022082F03AtanReduced - ((q11EdgeS004G022082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082F03AtanReduced * ((q11EdgeS004G022082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4593190815381529199423) (44551319037576116797692) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G022082F03AtanRatio = N3.frac (-4593190815381529199423) (44551319037576116797692) := rfl
  have hInt35 : (44551319037576116797692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (44551319037576116797692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-4593190815381529199423 : Int) * 44551319037576116797692 = (-4593190815381529199423 : Int) * 44551319037576116797692 := rfl
  have hBridge38 : ((q11EdgeS004G022082F03AtanReduced - ((q11EdgeS004G022082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082F03AtanReduced * ((q11EdgeS004G022082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G022082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G022082F03AtanDown_exact : rdn q11EdgeS004G022082F03AtanRatio = q11EdgeS004G022082F03AtanDown := by
  have hBridge1 : q11EdgeS004G022082F03AtanRatio = N3.frac (-4593190815381529199423) (44551319037576116797692) := rfl
  have hInt2 : 0 < (44551319037576116797692 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-113358410463 : Int) * 44551319037576116797692 ≤ (-4593190815381529199423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23701700016742017078148 rfl
  have hInt4 : (-4593190815381529199423 : Int) * 1099511627776 < ((-113358410463 : Int)+1) * 44551319037576116797692 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20849619020834099719543 rfl
  have hBridge5 : (rdn q11EdgeS004G022082F03AtanRatio) = N3.frac (-113358410463) 1099511627776 := root129_rdn_cert (-113358410463 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082F03AtanDown = N3.frac (-113358410463) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-113358410463 : Int) * 1099511627776 = (-113358410463 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G022082F03AtanRatio) = q11EdgeS004G022082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G022082F03AtanUp_exact : rup q11EdgeS004G022082F03AtanRatio = q11EdgeS004G022082F03AtanUp := by
  have hBridge1 : q11EdgeS004G022082F03AtanRatio = N3.frac (-4593190815381529199423) (44551319037576116797692) := rfl
  have hInt2 : 0 < (44551319037576116797692 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-113358410462 : Int)-1) * 44551319037576116797692 < (-4593190815381529199423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23701700016742017078147 rfl
  have hInt4 : (-4593190815381529199423 : Int) * 1099511627776 ≤ (-113358410462 : Int) * 44551319037576116797692 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20849619020834099719544 rfl
  have hBridge5 : (rup q11EdgeS004G022082F03AtanRatio) = N3.frac (-113358410462) 1099511627776 := root129_rup_cert (-113358410462 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082F03AtanUp = N3.frac (-56679205231) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-113358410462 : Int) * 549755813888 = (-56679205231 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G022082F03AtanRatio) = q11EdgeS004G022082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G022082F03AtanH0 : Rat := ((990666042764522510399353556915736785134690864895655806436921508055212026213494009967358155268300443516214763706121550524957 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G022082F03AtanH1 : Rat := ((817149828988819267637795518114420347051964979673289521796238088710439589903908820744254445825229161 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G022082F03AtanH2 : Rat := ((135022762560677314751296143241557024640838926582454063959356034974179526557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G022082F03AtanH3 : Rat := ((15944764593475188710257082250135735491685194340231 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G022082F03AtanH4 : Rat := ((13182532852756639030898615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G022082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082F03AtanP1 : Rat := ((12850129222697987874369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G022082F03AtanP2 : Rat := ((165125821040036794046548690494602154927148161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G022082F03AtanP3 : Rat := ((2121888138368575059963922134692620738812505698175587706947517385409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G022082F03AtanP4 : Rat := ((27266536774146257975891474346317910468200140311841258869574544319496851875081300445681921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G022082F03AtanP5 : Rat := ((350378521003226155762344122837591132036214256855304222730716167746228004613945103726694125576337238383482582849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G022082F03AtanP6 : Rat := ((4502409271749257139536017745947229240898727247127640226084259244970300672974658128460321151929679191712836366059957559160307446097281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G022082F03AtanH6_exact : hsum (-q11EdgeS004G022082F03AtanDown ^ 2) 6 0 = q11EdgeS004G022082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G022082F03AtanDown = N3.frac (-113358410463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113358410463 : Int) * (-113358410463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12850129222697987874369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F03AtanDown ^ 2) = (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) := pow_two q11EdgeS004G022082F03AtanDown
  have hBridge8 : (q11EdgeS004G022082F03AtanDown ^ 2) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F03AtanDown ^ 2)) = N3.frac (-12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G022082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G022082F03AtanH5_exact : hsum (-q11EdgeS004G022082F03AtanDown ^ 2) 5 1 = q11EdgeS004G022082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G022082F03AtanDown = N3.frac (-113358410463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113358410463 : Int) * (-113358410463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12850129222697987874369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F03AtanDown ^ 2) = (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) := pow_two q11EdgeS004G022082F03AtanDown
  have hBridge8 : (q11EdgeS004G022082F03AtanDown ^ 2) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F03AtanDown ^ 2)) = N3.frac (-12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12850129222697987874369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F03AtanDown ^ 2)) * q11EdgeS004G022082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082F03AtanDown ^ 2)) * q11EdgeS004G022082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082F03AtanDown ^ 2)) * q11EdgeS004G022082F03AtanH6)) = q11EdgeS004G022082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F03AtanDown ^ 2) 5 0 q11EdgeS004G022082F03AtanH6 q11EdgeS004G022082F03AtanH5 q11EdgeS004G022082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_461c698905cf25a1 : q11EdgeS004G022082F03AtanH4 = N3.frac (13182532852756639030898615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G022082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F03AtanH4_exact : hsum (-q11EdgeS004G022082F03AtanDown ^ 2) 4 2 = q11EdgeS004G022082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G022082F03AtanDown = N3.frac (-113358410463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113358410463 : Int) * (-113358410463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12850129222697987874369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F03AtanDown ^ 2) = (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) := pow_two q11EdgeS004G022082F03AtanDown
  have hBridge8 : (q11EdgeS004G022082F03AtanDown ^ 2) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F03AtanDown ^ 2)) = N3.frac (-12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F03AtanH4 = N3.frac (13182532852756639030898615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_461c698905cf25a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12850129222697987874369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12850129222697987874369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F03AtanDown ^ 2)) * q11EdgeS004G022082F03AtanH5) = N3.frac (-12850129222697987874369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12850129222697987874369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13182532852756639030898615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082F03AtanDown ^ 2)) * q11EdgeS004G022082F03AtanH5)) = N3.frac (13182532852756639030898615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13182532852756639030898615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13182532852756639030898615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082F03AtanDown ^ 2)) * q11EdgeS004G022082F03AtanH5)) = q11EdgeS004G022082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F03AtanDown ^ 2) 4 1 q11EdgeS004G022082F03AtanH5 q11EdgeS004G022082F03AtanH4 q11EdgeS004G022082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9293978f07b060fe : q11EdgeS004G022082F03AtanH3 = N3.frac (15944764593475188710257082250135735491685194340231) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G022082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F03AtanH3_exact : hsum (-q11EdgeS004G022082F03AtanDown ^ 2) 3 3 = q11EdgeS004G022082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G022082F03AtanDown = N3.frac (-113358410463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113358410463 : Int) * (-113358410463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12850129222697987874369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F03AtanDown ^ 2) = (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) := pow_two q11EdgeS004G022082F03AtanDown
  have hBridge8 : (q11EdgeS004G022082F03AtanDown ^ 2) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F03AtanDown ^ 2)) = N3.frac (-12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F03AtanH3 = N3.frac (15944764593475188710257082250135735491685194340231) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9293978f07b060fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F03AtanH4 = N3.frac (13182532852756639030898615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_461c698905cf25a1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12850129222697987874369 : Int) * (13182532852756639030898615 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-18821916737820484283350129963339674932866233215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F03AtanDown ^ 2)) * q11EdgeS004G022082F03AtanH4) = N3.frac (-18821916737820484283350129963339674932866233215) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-18821916737820484283350129963339674932866233215 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15944764593475188710257082250135735491685194340231 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082F03AtanDown ^ 2)) * q11EdgeS004G022082F03AtanH4)) = N3.frac (15944764593475188710257082250135735491685194340231) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15944764593475188710257082250135735491685194340231 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15944764593475188710257082250135735491685194340231 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082F03AtanDown ^ 2)) * q11EdgeS004G022082F03AtanH4)) = q11EdgeS004G022082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F03AtanDown ^ 2) 3 2 q11EdgeS004G022082F03AtanH4 q11EdgeS004G022082F03AtanH3 q11EdgeS004G022082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_88f18fbad570b3e1 : q11EdgeS004G022082F03AtanH2 = N3.frac (135022762560677314751296143241557024640838926582454063959356034974179526557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G022082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F03AtanH2_exact : hsum (-q11EdgeS004G022082F03AtanDown ^ 2) 2 4 = q11EdgeS004G022082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G022082F03AtanDown = N3.frac (-113358410463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113358410463 : Int) * (-113358410463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12850129222697987874369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F03AtanDown ^ 2) = (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) := pow_two q11EdgeS004G022082F03AtanDown
  have hBridge8 : (q11EdgeS004G022082F03AtanDown ^ 2) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F03AtanDown ^ 2)) = N3.frac (-12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F03AtanH2 = N3.frac (135022762560677314751296143241557024640838926582454063959356034974179526557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_88f18fbad570b3e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F03AtanH3 = N3.frac (15944764593475188710257082250135735491685194340231) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9293978f07b060fe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12850129222697987874369 : Int) * (15944764593475188710257082250135735491685194340231 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-204892285451655725323552863129540215575466695393719163201528505070439239 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F03AtanDown ^ 2)) * q11EdgeS004G022082F03AtanH3) = N3.frac (-204892285451655725323552863129540215575466695393719163201528505070439239) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-204892285451655725323552863129540215575466695393719163201528505070439239 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135022762560677314751296143241557024640838926582454063959356034974179526557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082F03AtanDown ^ 2)) * q11EdgeS004G022082F03AtanH3)) = N3.frac (135022762560677314751296143241557024640838926582454063959356034974179526557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135022762560677314751296143241557024640838926582454063959356034974179526557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135022762560677314751296143241557024640838926582454063959356034974179526557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082F03AtanDown ^ 2)) * q11EdgeS004G022082F03AtanH3)) = q11EdgeS004G022082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F03AtanDown ^ 2) 2 3 q11EdgeS004G022082F03AtanH3 q11EdgeS004G022082F03AtanH2 q11EdgeS004G022082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e5748fc3826c6967 : q11EdgeS004G022082F03AtanH1 = N3.frac (817149828988819267637795518114420347051964979673289521796238088710439589903908820744254445825229161) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G022082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F03AtanH1_exact : hsum (-q11EdgeS004G022082F03AtanDown ^ 2) 1 5 = q11EdgeS004G022082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G022082F03AtanDown = N3.frac (-113358410463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113358410463 : Int) * (-113358410463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12850129222697987874369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F03AtanDown ^ 2) = (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) := pow_two q11EdgeS004G022082F03AtanDown
  have hBridge8 : (q11EdgeS004G022082F03AtanDown ^ 2) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F03AtanDown ^ 2)) = N3.frac (-12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F03AtanH1 = N3.frac (817149828988819267637795518114420347051964979673289521796238088710439589903908820744254445825229161) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e5748fc3826c6967
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F03AtanH2 = N3.frac (135022762560677314751296143241557024640838926582454063959356034974179526557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_88f18fbad570b3e1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12850129222697987874369 : Int) * (135022762560677314751296143241557024640838926582454063959356034974179526557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1735059946910371361429279586952405690025420478007264877790976767038334840545930338195319215117533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F03AtanDown ^ 2)) * q11EdgeS004G022082F03AtanH2) = N3.frac (-1735059946910371361429279586952405690025420478007264877790976767038334840545930338195319215117533) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1735059946910371361429279586952405690025420478007264877790976767038334840545930338195319215117533 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (817149828988819267637795518114420347051964979673289521796238088710439589903908820744254445825229161 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082F03AtanDown ^ 2)) * q11EdgeS004G022082F03AtanH2)) = N3.frac (817149828988819267637795518114420347051964979673289521796238088710439589903908820744254445825229161) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (817149828988819267637795518114420347051964979673289521796238088710439589903908820744254445825229161 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (817149828988819267637795518114420347051964979673289521796238088710439589903908820744254445825229161 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082F03AtanDown ^ 2)) * q11EdgeS004G022082F03AtanH2)) = q11EdgeS004G022082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F03AtanDown ^ 2) 1 4 q11EdgeS004G022082F03AtanH2 q11EdgeS004G022082F03AtanH1 q11EdgeS004G022082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_35d76e6fc1e71961 : q11EdgeS004G022082F03AtanH0 = N3.frac (990666042764522510399353556915736785134690864895655806436921508055212026213494009967358155268300443516214763706121550524957) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G022082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F03AtanH0_exact : hsum (-q11EdgeS004G022082F03AtanDown ^ 2) 0 6 = q11EdgeS004G022082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G022082F03AtanDown = N3.frac (-113358410463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113358410463 : Int) * (-113358410463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12850129222697987874369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F03AtanDown ^ 2) = (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) := pow_two q11EdgeS004G022082F03AtanDown
  have hBridge8 : (q11EdgeS004G022082F03AtanDown ^ 2) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F03AtanDown ^ 2)) = N3.frac (-12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F03AtanH0 = N3.frac (990666042764522510399353556915736785134690864895655806436921508055212026213494009967358155268300443516214763706121550524957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_35d76e6fc1e71961
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F03AtanH1 = N3.frac (817149828988819267637795518114420347051964979673289521796238088710439589903908820744254445825229161) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e5748fc3826c6967
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12850129222697987874369 : Int) * (817149828988819267637795518114420347051964979673289521796238088710439589903908820744254445825229161 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3500160298937296618175324305422786482245865343595246002882344212937308262989849965055305744552621586607957503386234424803 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F03AtanDown ^ 2)) * q11EdgeS004G022082F03AtanH1) = N3.frac (-3500160298937296618175324305422786482245865343595246002882344212937308262989849965055305744552621586607957503386234424803) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3500160298937296618175324305422786482245865343595246002882344212937308262989849965055305744552621586607957503386234424803 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990666042764522510399353556915736785134690864895655806436921508055212026213494009967358155268300443516214763706121550524957 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082F03AtanDown ^ 2)) * q11EdgeS004G022082F03AtanH1)) = N3.frac (990666042764522510399353556915736785134690864895655806436921508055212026213494009967358155268300443516214763706121550524957) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990666042764522510399353556915736785134690864895655806436921508055212026213494009967358155268300443516214763706121550524957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990666042764522510399353556915736785134690864895655806436921508055212026213494009967358155268300443516214763706121550524957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082F03AtanDown ^ 2)) * q11EdgeS004G022082F03AtanH1)) = q11EdgeS004G022082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F03AtanDown ^ 2) 0 5 q11EdgeS004G022082F03AtanH1 q11EdgeS004G022082F03AtanH0 q11EdgeS004G022082F03AtanH1_exact hBridge33
theorem q11EdgeS004G022082F03AtanP0_exact : (q11EdgeS004G022082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G022082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G022082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_000f69a431da072f : q11EdgeS004G022082F03AtanP1 = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G022082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F03AtanP1_exact : (q11EdgeS004G022082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G022082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G022082F03AtanP1 = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_000f69a431da072f
  have hBridge2 : q11EdgeS004G022082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082F03AtanDown = N3.frac (-113358410463) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113358410463 : Int) * (-113358410463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12850129222697987874369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F03AtanDown ^ 2) = (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) := pow_two q11EdgeS004G022082F03AtanDown
  have hBridge10 : (q11EdgeS004G022082F03AtanDown ^ 2) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12850129222697987874369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12850129222697987874369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F03AtanP0 * (q11EdgeS004G022082F03AtanDown ^ 2)) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12850129222697987874369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12850129222697987874369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F03AtanP0 * (q11EdgeS004G022082F03AtanDown ^ 2)) = q11EdgeS004G022082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F03AtanDown ^ 2) 0 q11EdgeS004G022082F03AtanP0 q11EdgeS004G022082F03AtanP1 q11EdgeS004G022082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_785f6f19d0b1be4d : q11EdgeS004G022082F03AtanP2 = N3.frac (165125821040036794046548690494602154927148161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G022082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F03AtanP2_exact : (q11EdgeS004G022082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G022082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G022082F03AtanP2 = N3.frac (165125821040036794046548690494602154927148161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_785f6f19d0b1be4d
  have hBridge2 : q11EdgeS004G022082F03AtanP1 = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_000f69a431da072f
  have hBridge3 : q11EdgeS004G022082F03AtanDown = N3.frac (-113358410463) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113358410463 : Int) * (-113358410463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12850129222697987874369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F03AtanDown ^ 2) = (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) := pow_two q11EdgeS004G022082F03AtanDown
  have hBridge10 : (q11EdgeS004G022082F03AtanDown ^ 2) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12850129222697987874369 : Int) * (12850129222697987874369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (165125821040036794046548690494602154927148161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F03AtanP1 * (q11EdgeS004G022082F03AtanDown ^ 2)) = N3.frac (165125821040036794046548690494602154927148161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (165125821040036794046548690494602154927148161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (165125821040036794046548690494602154927148161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F03AtanP1 * (q11EdgeS004G022082F03AtanDown ^ 2)) = q11EdgeS004G022082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F03AtanDown ^ 2) 1 q11EdgeS004G022082F03AtanP1 q11EdgeS004G022082F03AtanP2 q11EdgeS004G022082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_670949d7d8796166 : q11EdgeS004G022082F03AtanP3 = N3.frac (2121888138368575059963922134692620738812505698175587706947517385409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G022082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F03AtanP3_exact : (q11EdgeS004G022082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G022082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G022082F03AtanP3 = N3.frac (2121888138368575059963922134692620738812505698175587706947517385409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_670949d7d8796166
  have hBridge2 : q11EdgeS004G022082F03AtanP2 = N3.frac (165125821040036794046548690494602154927148161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_785f6f19d0b1be4d
  have hBridge3 : q11EdgeS004G022082F03AtanDown = N3.frac (-113358410463) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113358410463 : Int) * (-113358410463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12850129222697987874369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F03AtanDown ^ 2) = (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) := pow_two q11EdgeS004G022082F03AtanDown
  have hBridge10 : (q11EdgeS004G022082F03AtanDown ^ 2) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (165125821040036794046548690494602154927148161 : Int) * (12850129222697987874369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2121888138368575059963922134692620738812505698175587706947517385409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F03AtanP2 * (q11EdgeS004G022082F03AtanDown ^ 2)) = N3.frac (2121888138368575059963922134692620738812505698175587706947517385409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2121888138368575059963922134692620738812505698175587706947517385409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2121888138368575059963922134692620738812505698175587706947517385409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F03AtanP2 * (q11EdgeS004G022082F03AtanDown ^ 2)) = q11EdgeS004G022082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F03AtanDown ^ 2) 2 q11EdgeS004G022082F03AtanP2 q11EdgeS004G022082F03AtanP3 q11EdgeS004G022082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_382222e9f8b50439 : q11EdgeS004G022082F03AtanP4 = N3.frac (27266536774146257975891474346317910468200140311841258869574544319496851875081300445681921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G022082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F03AtanP4_exact : (q11EdgeS004G022082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G022082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G022082F03AtanP4 = N3.frac (27266536774146257975891474346317910468200140311841258869574544319496851875081300445681921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_382222e9f8b50439
  have hBridge2 : q11EdgeS004G022082F03AtanP3 = N3.frac (2121888138368575059963922134692620738812505698175587706947517385409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_670949d7d8796166
  have hBridge3 : q11EdgeS004G022082F03AtanDown = N3.frac (-113358410463) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113358410463 : Int) * (-113358410463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12850129222697987874369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F03AtanDown ^ 2) = (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) := pow_two q11EdgeS004G022082F03AtanDown
  have hBridge10 : (q11EdgeS004G022082F03AtanDown ^ 2) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2121888138368575059963922134692620738812505698175587706947517385409 : Int) * (12850129222697987874369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (27266536774146257975891474346317910468200140311841258869574544319496851875081300445681921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F03AtanP3 * (q11EdgeS004G022082F03AtanDown ^ 2)) = N3.frac (27266536774146257975891474346317910468200140311841258869574544319496851875081300445681921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27266536774146257975891474346317910468200140311841258869574544319496851875081300445681921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (27266536774146257975891474346317910468200140311841258869574544319496851875081300445681921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F03AtanP3 * (q11EdgeS004G022082F03AtanDown ^ 2)) = q11EdgeS004G022082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F03AtanDown ^ 2) 3 q11EdgeS004G022082F03AtanP3 q11EdgeS004G022082F03AtanP4 q11EdgeS004G022082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b157a269b335b708 : q11EdgeS004G022082F03AtanP5 = N3.frac (350378521003226155762344122837591132036214256855304222730716167746228004613945103726694125576337238383482582849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G022082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F03AtanP5_exact : (q11EdgeS004G022082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G022082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G022082F03AtanP5 = N3.frac (350378521003226155762344122837591132036214256855304222730716167746228004613945103726694125576337238383482582849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b157a269b335b708
  have hBridge2 : q11EdgeS004G022082F03AtanP4 = N3.frac (27266536774146257975891474346317910468200140311841258869574544319496851875081300445681921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_382222e9f8b50439
  have hBridge3 : q11EdgeS004G022082F03AtanDown = N3.frac (-113358410463) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113358410463 : Int) * (-113358410463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12850129222697987874369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F03AtanDown ^ 2) = (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) := pow_two q11EdgeS004G022082F03AtanDown
  have hBridge10 : (q11EdgeS004G022082F03AtanDown ^ 2) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27266536774146257975891474346317910468200140311841258869574544319496851875081300445681921 : Int) * (12850129222697987874369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (350378521003226155762344122837591132036214256855304222730716167746228004613945103726694125576337238383482582849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F03AtanP4 * (q11EdgeS004G022082F03AtanDown ^ 2)) = N3.frac (350378521003226155762344122837591132036214256855304222730716167746228004613945103726694125576337238383482582849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (350378521003226155762344122837591132036214256855304222730716167746228004613945103726694125576337238383482582849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (350378521003226155762344122837591132036214256855304222730716167746228004613945103726694125576337238383482582849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F03AtanP4 * (q11EdgeS004G022082F03AtanDown ^ 2)) = q11EdgeS004G022082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F03AtanDown ^ 2) 4 q11EdgeS004G022082F03AtanP4 q11EdgeS004G022082F03AtanP5 q11EdgeS004G022082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5733515e7278b421 : q11EdgeS004G022082F03AtanP6 = N3.frac (4502409271749257139536017745947229240898727247127640226084259244970300672974658128460321151929679191712836366059957559160307446097281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G022082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F03AtanP6_exact : (q11EdgeS004G022082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G022082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G022082F03AtanP6 = N3.frac (4502409271749257139536017745947229240898727247127640226084259244970300672974658128460321151929679191712836366059957559160307446097281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5733515e7278b421
  have hBridge2 : q11EdgeS004G022082F03AtanP5 = N3.frac (350378521003226155762344122837591132036214256855304222730716167746228004613945103726694125576337238383482582849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b157a269b335b708
  have hBridge3 : q11EdgeS004G022082F03AtanDown = N3.frac (-113358410463) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113358410463 : Int) * (-113358410463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12850129222697987874369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F03AtanDown ^ 2) = (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanDown) := pow_two q11EdgeS004G022082F03AtanDown
  have hBridge10 : (q11EdgeS004G022082F03AtanDown ^ 2) = N3.frac (12850129222697987874369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (350378521003226155762344122837591132036214256855304222730716167746228004613945103726694125576337238383482582849 : Int) * (12850129222697987874369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4502409271749257139536017745947229240898727247127640226084259244970300672974658128460321151929679191712836366059957559160307446097281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F03AtanP5 * (q11EdgeS004G022082F03AtanDown ^ 2)) = N3.frac (4502409271749257139536017745947229240898727247127640226084259244970300672974658128460321151929679191712836366059957559160307446097281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4502409271749257139536017745947229240898727247127640226084259244970300672974658128460321151929679191712836366059957559160307446097281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4502409271749257139536017745947229240898727247127640226084259244970300672974658128460321151929679191712836366059957559160307446097281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F03AtanP5 * (q11EdgeS004G022082F03AtanDown ^ 2)) = q11EdgeS004G022082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F03AtanDown ^ 2) 5 q11EdgeS004G022082F03AtanP5 q11EdgeS004G022082F03AtanP6 q11EdgeS004G022082F03AtanP5_exact hBridge19
def q11EdgeS004G022082F03AtanSeries : QI := ⟨((-1764915957460873941970441956429424712562586251750069009578159194183950533200058378189190170789815027420327322957047777011576708362490862316644457821344934480863 : Rat) / (5005 * 2 ^ 520)), ((-1764915957444856593288219901026713898410407950078186213424794497223454644441523115361209922312074104934635626561481751016250539161783211820808802416576738800673 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G022082F03AtanShifted : QI := ⟨((233040881010124103355255209107194354739875874906061680780409310817750631426401200875340886033074794884732376335513314393733056965087426413327653383714819771786930738069114961 : Rat) / (477313995361328125 * 2 ^ 520)), ((233040881011651636764047739900543097775732380793215799242571158946804999667954941609556039928514533256253859508604879148504054702897753198444941110565975766437955843697799087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G022082F03AtanPositive : QI := ⟨((2340445005483959133232948774306723397438649042976998262744960210683485795241456353124733509815917394686710232268934353563743635903739146291233255775946795805060368570985091153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2340445005485486666649932965096332235504213556080463448085544205532762933118692030507609238536859831131827098848071493471784727568578692154051109687304029995827348316906188719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G022082F03AtanValue : QI := ⟨((785355623547 : Rat) / 549755813888), ((196338905887 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_8ead279586713c0b : q11EdgeS004G022082F03AtanSeries.lo = N3.frac (-1764915957460873941970441956429424712562586251750069009578159194183950533200058378189190170789815027420327322957047777011576708362490862316644457821344934480863) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G022082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7984ff8d39352662 : q11EdgeS004G022082F03AtanSeries.hi = N3.frac (-1764915957444856593288219901026713898410407950078186213424794497223454644441523115361209922312074104934635626561481751016250539161783211820808802416576738800673) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G022082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F03AtanSeries_exact : atser q11EdgeS004G022082F03AtanRatio = q11EdgeS004G022082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G022082F03AtanRatio q11EdgeS004G022082F03AtanDown q11EdgeS004G022082F03AtanUp q11EdgeS004G022082F03AtanH0 q11EdgeS004G022082F03AtanP6 q11EdgeS004G022082F03AtanSeries
    q11EdgeS004G022082F03AtanDown_exact q11EdgeS004G022082F03AtanUp_exact q11EdgeS004G022082F03AtanH0_exact q11EdgeS004G022082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F03AtanDown = N3.frac (-113358410463) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G022082F03AtanUp = N3.frac (-56679205231) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G022082F03AtanH0 = N3.frac (990666042764522510399353556915736785134690864895655806436921508055212026213494009967358155268300443516214763706121550524957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_35d76e6fc1e71961
  have hBridge7 : q11EdgeS004G022082F03AtanP6 = N3.frac (4502409271749257139536017745947229240898727247127640226084259244970300672974658128460321151929679191712836366059957559160307446097281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5733515e7278b421
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-113358410463 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113358410462 rfl
  have hBridge11 : q11EdgeS004G022082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-113358410463 : Int) * (990666042764522510399353556915736785134690864895655806436921508055212026213494009967358155268300443516214763706121550524957 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-112300327907456653988053106554713122793366323803458228571645825828235685734003169651271598996634487568516020180259081830178068731425091 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanH0) = N3.frac (-112300327907456653988053106554713122793366323803458228571645825828235685734003169651271598996634487568516020180259081830178068731425091) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G022082F03AtanDown) = N3.frac (113358410463) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-113358410463) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (113358410463 : Int) * (4502409271749257139536017745947229240898727247127640226084259244970300672974658128460321151929679191712836366059957559160307446097281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (510385958299369200838857165017538067027353830294177078501049578714645811931586427323104467349245558326093772809777991059653737091970827026251103 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G022082F03AtanDown) * q11EdgeS004G022082F03AtanP6) = N3.frac (510385958299369200838857165017538067027353830294177078501049578714645811931586427323104467349245558326093772809777991059653737091970827026251103) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (510385958299369200838857165017538067027353830294177078501049578714645811931586427323104467349245558326093772809777991059653737091970827026251103 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (510385958299369200838857165017538067027353830294177078501049578714645811931586427323104467349245558326093772809777991059653737091970827026251103 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G022082F03AtanDown) * q11EdgeS004G022082F03AtanP6) / (13 : Rat)) = N3.frac (510385958299369200838857165017538067027353830294177078501049578714645811931586427323104467349245558326093772809777991059653737091970827026251103) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-112300327907456653988053106554713122793366323803458228571645825828235685734003169651271598996634487568516020180259081830178068731425091 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (510385958299369200838857165017538067027353830294177078501049578714645811931586427323104467349245558326093772809777991059653737091970827026251103 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1764915957460873941970441956429424712562586251750069009578159194183950533200058378189190170789815027420327322957047777011576708362490862316644457821344934480863 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanH0) - (((-q11EdgeS004G022082F03AtanDown) * q11EdgeS004G022082F03AtanP6) / (13 : Rat))) = N3.frac (-1764915957460873941970441956429424712562586251750069009578159194183950533200058378189190170789815027420327322957047777011576708362490862316644457821344934480863) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-112300327907456653988053106554713122793366323803458228571645825828235685734003169651271598996634487568516020180259081830178068731425091 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (510385958299369200838857165017538067027353830294177078501049578714645811931586427323104467349245558326093772809777991059653737091970827026251103 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1764915957460480944782551442144778792545522747438457947128832677833504725024448100914002849240776236980468403877136684806513179309374928939083640284534721131553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanH0) + (((-q11EdgeS004G022082F03AtanDown) * q11EdgeS004G022082F03AtanP6) / (13 : Rat))) = N3.frac (-1764915957460480944782551442144778792545522747438457947128832677833504725024448100914002849240776236980468403877136684806513179309374928939083640284534721131553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-56679205231 : Int) * 1099511627776 - (-113358410463 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G022082F03AtanUp - q11EdgeS004G022082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1764915957460480944782551442144778792545522747438457947128832677833504725024448100914002849240776236980468403877136684806513179309374928939083640284534721131553 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1764915957444856593288219901026713898410407950078186213424794497223454644441523115361209922312074104934635626561481751016250539161783211820808802416576738800673 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanH0) + (((-q11EdgeS004G022082F03AtanDown) * q11EdgeS004G022082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G022082F03AtanUp - q11EdgeS004G022082F03AtanDown)) = N3.frac (-1764915957444856593288219901026713898410407950078186213424794497223454644441523115361209922312074104934635626561481751016250539161783211820808802416576738800673) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G022082F03AtanSeries.lo = N3.frac (-1764915957460873941970441956429424712562586251750069009578159194183950533200058378189190170789815027420327322957047777011576708362490862316644457821344934480863) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ead279586713c0b
  have hBridge53 : q11EdgeS004G022082F03AtanSeries.hi = N3.frac (-1764915957444856593288219901026713898410407950078186213424794497223454644441523115361209922312074104934635626561481751016250539161783211820808802416576738800673) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7984ff8d39352662
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1764915957460873941970441956429424712562586251750069009578159194183950533200058378189190170789815027420327322957047777011576708362490862316644457821344934480863 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1764915957460873941970441956429424712562586251750069009578159194183950533200058378189190170789815027420327322957047777011576708362490862316644457821344934480863 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanH0) - (((-q11EdgeS004G022082F03AtanDown) * q11EdgeS004G022082F03AtanP6) / (13 : Rat))) = q11EdgeS004G022082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1764915957444856593288219901026713898410407950078186213424794497223454644441523115361209922312074104934635626561481751016250539161783211820808802416576738800673 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1764915957444856593288219901026713898410407950078186213424794497223454644441523115361209922312074104934635626561481751016250539161783211820808802416576738800673 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G022082F03AtanDown * q11EdgeS004G022082F03AtanH0) + (((-q11EdgeS004G022082F03AtanDown) * q11EdgeS004G022082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G022082F03AtanUp - q11EdgeS004G022082F03AtanDown)) = q11EdgeS004G022082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5f0ea60be6395975 : q11EdgeS004G022082F03AtanShifted.lo = N3.frac (233040881010124103355255209107194354739875874906061680780409310817750631426401200875340886033074794884732376335513314393733056965087426413327653383714819771786930738069114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G022082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0eaa8b0bfaa5ebbc : q11EdgeS004G022082F03AtanShifted.hi = N3.frac (233040881011651636764047739900543097775732380793215799242571158946804999667954941609556039928514533256253859508604879148504054702897753198444941110565975766437955843697799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G022082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F03AtanShifted_exact : atanS q11EdgeS004G022082F03AtanReduced = q11EdgeS004G022082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G022082F03AtanReduced q11EdgeS004G022082F03AtanRatio q11EdgeS004G022082F03AtanIndex q11EdgeS004G022082F03AtanSeries q11EdgeS004G022082F03AtanShifted
    q11EdgeS004G022082F03AtanIndex_exact q11EdgeS004G022082F03AtanRatio_exact q11EdgeS004G022082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G022082F03AtanSeries.lo = N3.frac (-1764915957460873941970441956429424712562586251750069009578159194183950533200058378189190170789815027420327322957047777011576708362490862316644457821344934480863) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ead279586713c0b
  have hBridge9 : q11EdgeS004G022082F03AtanSeries.hi = N3.frac (-1764915957444856593288219901026713898410407950078186213424794497223454644441523115361209922312074104934635626561481751016250539161783211820808802416576738800673) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7984ff8d39352662
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1764915957460873941970441956429424712562586251750069009578159194183950533200058378189190170789815027420327322957047777011576708362490862316644457821344934480863 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (233040881010124103355255209107194354739875874906061680780409310817750631426401200875340886033074794884732376335513314393733056965087426413327653383714819771786930738069114961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G022082F03AtanSeries.lo) = N3.frac (233040881010124103355255209107194354739875874906061680780409310817750631426401200875340886033074794884732376335513314393733056965087426413327653383714819771786930738069114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1764915957444856593288219901026713898410407950078186213424794497223454644441523115361209922312074104934635626561481751016250539161783211820808802416576738800673 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (233040881011651636764047739900543097775732380793215799242571158946804999667954941609556039928514533256253859508604879148504054702897753198444941110565975766437955843697799087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G022082F03AtanSeries.hi) = N3.frac (233040881011651636764047739900543097775732380793215799242571158946804999667954941609556039928514533256253859508604879148504054702897753198444941110565975766437955843697799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G022082F03AtanShifted.lo = N3.frac (233040881010124103355255209107194354739875874906061680780409310817750631426401200875340886033074794884732376335513314393733056965087426413327653383714819771786930738069114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f0ea60be6395975
  have hBridge21 : q11EdgeS004G022082F03AtanShifted.hi = N3.frac (233040881011651636764047739900543097775732380793215799242571158946804999667954941609556039928514533256253859508604879148504054702897753198444941110565975766437955843697799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0eaa8b0bfaa5ebbc
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (233040881010124103355255209107194354739875874906061680780409310817750631426401200875340886033074794884732376335513314393733056965087426413327653383714819771786930738069114961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (233040881010124103355255209107194354739875874906061680780409310817750631426401200875340886033074794884732376335513314393733056965087426413327653383714819771786930738069114961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G022082F03AtanSeries.lo) = q11EdgeS004G022082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (233040881011651636764047739900543097775732380793215799242571158946804999667954941609556039928514533256253859508604879148504054702897753198444941110565975766437955843697799087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (233040881011651636764047739900543097775732380793215799242571158946804999667954941609556039928514533256253859508604879148504054702897753198444941110565975766437955843697799087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G022082F03AtanSeries.hi) = q11EdgeS004G022082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G022082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2b548eccf2a9db67 : q11EdgeS004G022082F03AtanPositive.lo = N3.frac (2340445005483959133232948774306723397438649042976998262744960210683485795241456353124733509815917394686710232268934353563743635903739146291233255775946795805060368570985091153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G022082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81e61f5bbbf54528 : q11EdgeS004G022082F03AtanPositive.hi = N3.frac (2340445005485486666649932965096332235504213556080463448085544205532762933118692030507609238536859831131827098848071493471784727568578692154051109687304029995827348316906188719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G022082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F03AtanPositive_exact : atanP q11EdgeS004G022082F03AtanMagnitude = q11EdgeS004G022082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G022082F03AtanMagnitude q11EdgeS004G022082F03AtanReduced q11EdgeS004G022082F03AtanShifted q11EdgeS004G022082F03AtanPositive
    q11EdgeS004G022082F03AtanReduced_exact q11EdgeS004G022082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F03AtanMagnitude = N3.frac (10752850997981529199423) (1539915045650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1539915045650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1539915045649999999999 rfl
  have hInt7 : (1 : Int) * 1539915045650000000000 < (10752850997981529199423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9212935952331529199422 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G022082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G022082F03AtanShifted.lo = N3.frac (233040881010124103355255209107194354739875874906061680780409310817750631426401200875340886033074794884732376335513314393733056965087426413327653383714819771786930738069114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f0ea60be6395975
  have hBridge24 : q11EdgeS004G022082F03AtanShifted.hi = N3.frac (233040881011651636764047739900543097775732380793215799242571158946804999667954941609556039928514533256253859508604879148504054702897753198444941110565975766437955843697799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0eaa8b0bfaa5ebbc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (233040881011651636764047739900543097775732380793215799242571158946804999667954941609556039928514533256253859508604879148504054702897753198444941110565975766437955843697799087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2340445005483959133232948774306723397438649042976998262744960210683485795241456353124733509815917394686710232268934353563743635903739146291233255775946795805060368570985091153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082F03AtanShifted.hi) = N3.frac (2340445005483959133232948774306723397438649042976998262744960210683485795241456353124733509815917394686710232268934353563743635903739146291233255775946795805060368570985091153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (233040881010124103355255209107194354739875874906061680780409310817750631426401200875340886033074794884732376335513314393733056965087426413327653383714819771786930738069114961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2340445005485486666649932965096332235504213556080463448085544205532762933118692030507609238536859831131827098848071493471784727568578692154051109687304029995827348316906188719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082F03AtanShifted.lo) = N3.frac (2340445005485486666649932965096332235504213556080463448085544205532762933118692030507609238536859831131827098848071493471784727568578692154051109687304029995827348316906188719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G022082F03AtanPositive.lo = N3.frac (2340445005483959133232948774306723397438649042976998262744960210683485795241456353124733509815917394686710232268934353563743635903739146291233255775946795805060368570985091153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b548eccf2a9db67
  have hBridge46 : q11EdgeS004G022082F03AtanPositive.hi = N3.frac (2340445005485486666649932965096332235504213556080463448085544205532762933118692030507609238536859831131827098848071493471784727568578692154051109687304029995827348316906188719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81e61f5bbbf54528
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2340445005483959133232948774306723397438649042976998262744960210683485795241456353124733509815917394686710232268934353563743635903739146291233255775946795805060368570985091153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2340445005483959133232948774306723397438649042976998262744960210683485795241456353124733509815917394686710232268934353563743635903739146291233255775946795805060368570985091153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082F03AtanShifted.hi) = q11EdgeS004G022082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2340445005485486666649932965096332235504213556080463448085544205532762933118692030507609238536859831131827098848071493471784727568578692154051109687304029995827348316906188719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2340445005485486666649932965096332235504213556080463448085544205532762933118692030507609238536859831131827098848071493471784727568578692154051109687304029995827348316906188719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082F03AtanShifted.lo) = q11EdgeS004G022082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G022082F03AtanValue_exact : atanI q11EdgeS004G022082F03AtanArgument = q11EdgeS004G022082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G022082F03AtanArgument q11EdgeS004G022082F03AtanMagnitude q11EdgeS004G022082F03AtanPositive q11EdgeS004G022082F03AtanValue
    q11EdgeS004G022082F03AtanMagnitude_exact q11EdgeS004G022082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F03AtanArgument = N3.frac (10752850997981529199423) (1539915045650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1539915045650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1539915045649999999999 rfl
  have hInt7 : (0 : Int) * 1539915045650000000000 ≤ (10752850997981529199423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10752850997981529199423 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G022082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082F03AtanPositive.lo = N3.frac (2340445005483959133232948774306723397438649042976998262744960210683485795241456353124733509815917394686710232268934353563743635903739146291233255775946795805060368570985091153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b548eccf2a9db67
  have hBridge10 : q11EdgeS004G022082F03AtanPositive.hi = N3.frac (2340445005485486666649932965096332235504213556080463448085544205532762933118692030507609238536859831131827098848071493471784727568578692154051109687304029995827348316906188719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81e61f5bbbf54528
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1570711247094 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2340445005483959133232948774306723397438649042976998262744960210683485795241456353124733509815917394686710232268934353563743635903739146291233255775946795805060368570985091153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 732105218098565552508033650736447556074260005705188279600490472458644453281192929729263148063936168734946461359512173795428814691866399908836369304105553430328577462766665728 rfl
  have hInt13 : (2340445005483959133232948774306723397438649042976998262744960210683485795241456353124733509815917394686710232268934353563743635903739146291233255775946795805060368570985091153 : Int) * 1099511627776 < ((1570711247094 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 906226781153453453433567792525765819610169338339365647535896857273470511819346684989813533145178861919072324046331641744684422209349239314354558754377134569671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G022082F03AtanPositive.lo) = N3.frac (1570711247094) 1099511627776 := root129_rdn_cert (1570711247094 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1570711247096 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2340445005485486666649932965096332235504213556080463448085544205532762933118692030507609238536859831131827098848071493471784727568578692154051109687304029995827348316906188719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 773313972637069526507392495259062995121718101631675483645608787068314382608333388895799223420693997060617097780980006159070475274115708957006419769066875779257458715938258943 rfl
  have hInt17 : (2340445005485486666649932965096332235504213556080463448085544205532762933118692030507609238536859831131827098848071493471784727568578692154051109687304029995827348316906188719 : Int) * 1099511627776 ≤ (1570711247096 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 865018026614949479434208948003150380562711242412878443490778542663800582492206225823277457788421033593401687624863809381042761627099930266184508289415812220742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G022082F03AtanPositive.hi) = N3.frac (1570711247096) 1099511627776 := root129_rup_cert (1570711247096 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G022082F03AtanValue.lo = N3.frac (785355623547) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G022082F03AtanValue.hi = N3.frac (196338905887) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1570711247094 : Int) * 549755813888 = (785355623547 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G022082F03AtanPositive.lo) = q11EdgeS004G022082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1570711247096 : Int) * 137438953472 = (196338905887 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G022082F03AtanPositive.hi) = q11EdgeS004G022082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G022082F03 : EV := ⟨⟨((707868159143 : Rat) / 137438953472), ((88483519893 : Rat) / 17179869184)⟩, ⟨((1895200348571 : Rat) / 1099511627776), ((473800087143 : Rat) / 274877906944)⟩, ⟨((785355623547 : Rat) / 549755813888), ((196338905887 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G022082F03AtU_exact : edge q11EdgeS004G022082F03U q11EdgeS004G022082Y = q11EdgeS004G022082F03 := by
  refine q11Edge082_exact q11EdgeS004G022082F03U q11EdgeS004G022082Y q11EdgeS004G022082F03LogArgument q11EdgeS004G022082F03AtanArgument q11EdgeS004G022082F03LogValue q11EdgeS004G022082F03AtanValue q11EdgeS004G022082F03
    q11EdgeS004G022082F03LogArgument_exact q11EdgeS004G022082F03AtanArgument_exact q11EdgeS004G022082F03LogValue_exact q11EdgeS004G022082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F03U = N3.frac (32258552993944587598269) (5813945009834792405000) := rfl
  have hBridge5 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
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
  have hInt17 : 0 < (5813945009834792405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5813945009834792404999 rfl
  have hInt18 : (0 : Int) * 5813945009834792405000 ≤ (32258552993944587598269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32258552993944587598269 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G022082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1162789001966958481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1162789001966958480 rfl
  have hInt22 : (0 : Int) * 1162789001966958481 ≤ (923949027390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 923949027390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G022082F03LogValue.lo = N3.frac (1895200348571) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G022082F03LogValue.hi = N3.frac (473800087143) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1895200348571 : Int) * (1099511627776 : Int) = (1895200348571 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F03LogValue.lo) = N3.frac (1895200348571) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (473800087143 : Int) * (274877906944 : Int) = (473800087143 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F03LogValue.hi) = N3.frac (473800087143) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G022082F03AtanValue.lo = N3.frac (785355623547) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G022082F03AtanValue.hi = N3.frac (196338905887) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1895200348571 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (795688720795 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F03LogValue.lo) - (1 : Rat)) = N3.frac (795688720795) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1278500028312720985212118368256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32258552993944587598269 : Int) * (795688720795 : Int) * (1278500028312720985212118368256000 : Int) = (5133553353289897257436096393260771 : Int) * 5813945009834792405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F03LogValue.lo) - (1 : Rat))) = N3.frac (5133553353289897257436096393260771) (1278500028312720985212118368256000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4994140735596566348484837376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (923949027390000000 : Int) * (785355623547 : Int) * (4994140735596566348484837376 : Int) = (5668973160402481499627578125 : Int) * 1162789001966958481 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G022082Y * q11EdgeS004G022082F03AtanValue.lo) = N3.frac (5668973160402481499627578125) (4994140735596566348484837376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1278500028312720985212118368256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4994140735596566348484837376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1278500028312720985212118368256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((5133553353289897257436096393260771 : Int) * 4994140735596566348484837376 + (5668973160402481499627578125 : Int) * 1278500028312720985212118368256000) * (1278500028312720985212118368256000 : Int) = (6584810482352932521340756393260771 : Int) * 1278500028312720985212118368256000 * 4994140735596566348484837376 := rfl
  have hBridge57 : ((q11EdgeS004G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F03AtanValue.lo)) = N3.frac (6584810482352932521340756393260771) (1278500028312720985212118368256000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((473800087143 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (198922180199 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F03LogValue.hi) - (1 : Rat)) = N3.frac (198922180199) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1598125035390901231515147960320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (32258552993944587598269 : Int) * (198922180199 : Int) * (1598125035390901231515147960320000 : Int) = (6416941691620436210043606638475531 : Int) * 5813945009834792405000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F03LogValue.hi) - (1 : Rat))) = N3.frac (6416941691620436210043606638475531) (1598125035390901231515147960320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1248535183899141587121209344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (923949027390000000 : Int) * (196338905887 : Int) * (1248535183899141587121209344 : Int) = (1417243290102424962851015625 : Int) * 1162789001966958481 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G022082Y * q11EdgeS004G022082F03AtanValue.hi) = N3.frac (1417243290102424962851015625) (1248535183899141587121209344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1598125035390901231515147960320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1248535183899141587121209344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1598125035390901231515147960320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((6416941691620436210043606638475531 : Int) * 1248535183899141587121209344 + (1417243290102424962851015625 : Int) * 1598125035390901231515147960320000) * (1598125035390901231515147960320000 : Int) = (8231013102951540162492906638475531 : Int) * 1598125035390901231515147960320000 * 1248535183899141587121209344 := rfl
  have hBridge77 : ((q11EdgeS004G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F03AtanValue.hi)) = N3.frac (8231013102951540162492906638475531) (1598125035390901231515147960320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1278500028312720985212118368256000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5662945273144 : Int) * 1278500028312720985212118368256000 ≤ (6584810482352932521340756393260771 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 347086014562482222895619737911296 rfl
  have hInt80 : (6584810482352932521340756393260771 : Int) * 1099511627776 < ((5662945273144 : Int)+1) * 1278500028312720985212118368256000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 931414013750238762316498630344703 rfl
  have hBridge81 : (rdn ((q11EdgeS004G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F03AtanValue.lo))) = N3.frac (5662945273144) 1099511627776 := root129_rdn_cert (5662945273144 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1598125035390901231515147960320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5662945273152 : Int)-1) * 1598125035390901231515147960320000 < (8231013102951540162492906638475531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 653877546203464375304531587629055 rfl
  have hInt84 : (8231013102951540162492906638475531 : Int) * 1099511627776 ≤ (5662945273152 : Int) * 1598125035390901231515147960320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 944247489187436856210616372690944 rfl
  have hBridge85 : (rup ((q11EdgeS004G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F03AtanValue.hi))) = N3.frac (5662945273152) 1099511627776 := root129_rup_cert (5662945273152 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G022082F03.g.lo = N3.frac (707868159143) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5662945273144 : Int) * 137438953472 = (707868159143 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F03AtanValue.lo))) = q11EdgeS004G022082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G022082F03.g.hi = N3.frac (88483519893) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5662945273152 : Int) * 17179869184 = (88483519893 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F03AtanValue.hi))) = q11EdgeS004G022082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G022082F03.l.lo = N3.frac (1895200348571) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1895200348571 : Int) * 1099511627776 = (1895200348571 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F03LogValue.lo) = q11EdgeS004G022082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G022082F03.l.hi = N3.frac (473800087143) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (473800087143 : Int) * 274877906944 = (473800087143 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F03LogValue.hi) = q11EdgeS004G022082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G022082F03.a.lo = N3.frac (785355623547) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (785355623547 : Int) * 549755813888 = (785355623547 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G022082F03AtanValue.lo = q11EdgeS004G022082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G022082F03.a.hi = N3.frac (196338905887) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (196338905887 : Int) * 137438953472 = (196338905887 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G022082F03AtanValue.hi = q11EdgeS004G022082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G022082F03_exact : edge (q11EdgeS004G022082X + frequencyEdge 3) q11EdgeS004G022082Y = q11EdgeS004G022082F03 := by
  rw [q11EdgeS004G022082F03U_exact]
  exact q11EdgeS004G022082F03AtU_exact

end Li2Lean.P0.Q11Data
end
