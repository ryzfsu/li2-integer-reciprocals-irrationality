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
def q11EdgeS004G022082F02U : Rat := ((26444607984109795193269 : Rat) / 5813945009834792405000)
def q11EdgeS004G022082F02LogArgument : Rat := ((720659336563616700200366995903856977062906361 : Rat) / 33801956577382884354898591649445684025000000)
def q11EdgeS004G022082F02AtanArgument : Rat := ((26444607984109795193269 : Rat) / 4619745136950000000000)
theorem q11EdgeS004G022082F02U_exact : q11EdgeS004G022082X + frequencyEdge 2 = q11EdgeS004G022082F02U := by
  have hBridge1 : q11EdgeS004G022082X = N3.frac (11909745459522814180769) (5813945009834792405000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11909745459522814180769 : Int) * 2 + (5 : Int) * 5813945009834792405000) * (5813945009834792405000 : Int) = (26444607984109795193269 : Int) * 5813945009834792405000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G022082X + frequencyEdge 2) = N3.frac (26444607984109795193269) (5813945009834792405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G022082F02U = N3.frac (26444607984109795193269) (5813945009834792405000) := rfl
  have hInt9 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26444607984109795193269 : Int) * 5813945009834792405000 = (26444607984109795193269 : Int) * 5813945009834792405000 := rfl
  have hBridge12 : (q11EdgeS004G022082X + frequencyEdge 2) = q11EdgeS004G022082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G022082F02LogArgument_exact : q11EdgeS004G022082F02U ^ 2 + q11EdgeS004G022082Y ^ 2 = q11EdgeS004G022082F02LogArgument := by
  have hBridge1 : q11EdgeS004G022082F02U = N3.frac (26444607984109795193269) (5813945009834792405000) := rfl
  have hInt2 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26444607984109795193269 : Int) * (26444607984109795193269 : Int) * (33801956577382884354898591649445684025000000 : Int) = (699317291433243525945064495903856977062906361 : Int) * 5813945009834792405000 * 5813945009834792405000 := rfl
  have hBridge6 : (q11EdgeS004G022082F02U * q11EdgeS004G022082F02U) = N3.frac (699317291433243525945064495903856977062906361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F02U ^ 2) = (q11EdgeS004G022082F02U * q11EdgeS004G022082F02U) := pow_two q11EdgeS004G022082F02U
  have hBridge8 : (q11EdgeS004G022082F02U ^ 2) = N3.frac (699317291433243525945064495903856977062906361) (33801956577382884354898591649445684025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((699317291433243525945064495903856977062906361 : Int) * 1352078263095315374195943665977827361 + (853681805214926970212100000000000000 : Int) * 33801956577382884354898591649445684025000000) * (33801956577382884354898591649445684025000000 : Int) = (720659336563616700200366995903856977062906361 : Int) * 33801956577382884354898591649445684025000000 * 1352078263095315374195943665977827361 := rfl
  have hBridge21 : ((q11EdgeS004G022082F02U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = N3.frac (720659336563616700200366995903856977062906361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G022082F02LogArgument = N3.frac (720659336563616700200366995903856977062906361) (33801956577382884354898591649445684025000000) := rfl
  have hInt23 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (720659336563616700200366995903856977062906361 : Int) * 33801956577382884354898591649445684025000000 = (720659336563616700200366995903856977062906361 : Int) * 33801956577382884354898591649445684025000000 := rfl
  have hBridge26 : ((q11EdgeS004G022082F02U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = q11EdgeS004G022082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G022082F02AtanArgument_exact : q11EdgeS004G022082F02U / q11EdgeS004G022082Y = q11EdgeS004G022082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G022082F02U = N3.frac (26444607984109795193269) (5813945009834792405000) := rfl
  have hBridge2 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923949027390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26444607984109795193269 : Int) * 1162789001966958481 * (4619745136950000000000 : Int) = (26444607984109795193269 : Int) * 5813945009834792405000 * (923949027390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G022082F02U / q11EdgeS004G022082Y) = N3.frac (26444607984109795193269) (4619745136950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G022082F02AtanArgument = N3.frac (26444607984109795193269) (4619745136950000000000) := rfl
  have hInt10 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26444607984109795193269 : Int) * 4619745136950000000000 = (26444607984109795193269 : Int) * 4619745136950000000000 := rfl
  have hBridge13 : (q11EdgeS004G022082F02U / q11EdgeS004G022082Y) = q11EdgeS004G022082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G022082F02LogK : Int := 4
def q11EdgeS004G022082F02LogDown : Rat := ((366275635555 : Rat) / 274877906944)
def q11EdgeS004G022082F02LogUp : Rat := ((1465102542221 : Rat) / 1099511627776)
def q11EdgeS004G022082F02LogY : Rat := ((91397728611 : Rat) / 641153542499)
theorem q11EdgeS004G022082F02LogK_exact : logRed q11EdgeS004G022082F02LogArgument = q11EdgeS004G022082F02LogK := by
  have hBridge1 : q11EdgeS004G022082F02LogArgument = N3.frac (720659336563616700200366995903856977062906361) (33801956577382884354898591649445684025000000) := rfl
  have hInt2 : (33801956577382884354898591649445684025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (14379011515757010418878270519788969034647241 : Int) * 720659336563616700200366995903856977062906361 + (-306561215640386395706733425149076073453775274 : Int) * 33801956577382884354898591649445684025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G022082F02LogArgument.num = (720659336563616700200366995903856977062906361 : Int) ∧ q11EdgeS004G022082F02LogArgument.den = (33801956577382884354898591649445684025000000 : Nat) := N3.canonical hInt2 (14379011515757010418878270519788969034647241) (-306561215640386395706733425149076073453775274) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 720659336563616700200366995903856977062906361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (720659336563616700200366995903856977062906361 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 720659336563616700200366995903856977062906361 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (720659336563616700200366995903856977062906361 : Int) * 1 * (1081662610476252299356754932782261888800000000 : Int) = (720659336563616700200366995903856977062906361 : Int) * 33801956577382884354898591649445684025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G022082F02LogArgument / pow2z (5 : Int)) = N3.frac (720659336563616700200366995903856977062906361) (1081662610476252299356754932782261888800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (720659336563616700200366995903856977062906361 : Int) * 3 ≤ (4 : Int) * 1081662610476252299356754932782261888800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2164672432214159096825918743417476624011280917 rfl
  have hBridge42 : (q11EdgeS004G022082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (1081662610476252299356754932782261888800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1081662610476252299356754932782261888799999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (720659336563616700200366995903856977062906361 : Int) * 3 < (2 : Int) * 1081662610476252299356754932782261888800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1347211261654498112408877852952846411280916 rfl
  have hBridge46 : (q11EdgeS004G022082F02LogArgument / pow2z (5 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G022082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G022082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 720659336563616700200366995903856977062906361 : Int) - (Nat.log2 33801956577382884354898591649445684025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G022082F02LogArgument 5 he hBridge42 hBridge46
theorem q11EdgeS004G022082F02LogDown_exact : rdn (q11EdgeS004G022082F02LogArgument / pow2z q11EdgeS004G022082F02LogK) = q11EdgeS004G022082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G022082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G022082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F02LogArgument = N3.frac (720659336563616700200366995903856977062906361) (33801956577382884354898591649445684025000000) := rfl
  have hInt10 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (540831305238126149678377466391130944400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (720659336563616700200366995903856977062906361 : Int) * 1 * (540831305238126149678377466391130944400000000 : Int) = (720659336563616700200366995903856977062906361 : Int) * 33801956577382884354898591649445684025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F02LogArgument / pow2z q11EdgeS004G022082F02LogK) = N3.frac (720659336563616700200366995903856977062906361) (540831305238126149678377466391130944400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (540831305238126149678377466391130944400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1465102542220 : Int) * 540831305238126149678377466391130944400000000 ≤ (720659336563616700200366995903856977062906361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 495007852192239644428353745781395964574683136 rfl
  have hInt18 : (720659336563616700200366995903856977062906361 : Int) * 1099511627776 < ((1465102542220 : Int)+1) * 540831305238126149678377466391130944400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45823453045886505250023720609734979825316863 rfl
  have hBridge19 : (rdn (q11EdgeS004G022082F02LogArgument / pow2z q11EdgeS004G022082F02LogK)) = N3.frac (1465102542220) 1099511627776 := root129_rdn_cert (1465102542220 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082F02LogDown = N3.frac (366275635555) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465102542220 : Int) * 274877906944 = (366275635555 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G022082F02LogArgument / pow2z q11EdgeS004G022082F02LogK)) = q11EdgeS004G022082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082F02LogUp_exact : rup (q11EdgeS004G022082F02LogArgument / pow2z q11EdgeS004G022082F02LogK) = q11EdgeS004G022082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G022082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G022082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F02LogArgument = N3.frac (720659336563616700200366995903856977062906361) (33801956577382884354898591649445684025000000) := rfl
  have hInt10 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (540831305238126149678377466391130944400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (720659336563616700200366995903856977062906361 : Int) * 1 * (540831305238126149678377466391130944400000000 : Int) = (720659336563616700200366995903856977062906361 : Int) * 33801956577382884354898591649445684025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F02LogArgument / pow2z q11EdgeS004G022082F02LogK) = N3.frac (720659336563616700200366995903856977062906361) (540831305238126149678377466391130944400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (540831305238126149678377466391130944400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1465102542221 : Int)-1) * 540831305238126149678377466391130944400000000 < (720659336563616700200366995903856977062906361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495007852192239644428353745781395964574683135 rfl
  have hInt18 : (720659336563616700200366995903856977062906361 : Int) * 1099511627776 ≤ (1465102542221 : Int) * 540831305238126149678377466391130944400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45823453045886505250023720609734979825316864 rfl
  have hBridge19 : (rup (q11EdgeS004G022082F02LogArgument / pow2z q11EdgeS004G022082F02LogK)) = N3.frac (1465102542221) 1099511627776 := root129_rup_cert (1465102542221 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082F02LogUp = N3.frac (1465102542221) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465102542221 : Int) * 1099511627776 = (1465102542221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G022082F02LogArgument / pow2z q11EdgeS004G022082F02LogK)) = q11EdgeS004G022082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082F02LogY_exact : logCoordinate q11EdgeS004G022082F02LogDown = q11EdgeS004G022082F02LogY := by
  have hBridge1 : q11EdgeS004G022082F02LogDown = N3.frac (366275635555) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((366275635555 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (91397728611 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G022082F02LogDown - (1 : Rat)) = N3.frac (91397728611) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((366275635555 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (641153542499 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G022082F02LogDown + (1 : Rat)) = N3.frac (641153542499) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91397728611 : Int) * 274877906944 * (641153542499 : Int) = (91397728611 : Int) * 274877906944 * (641153542499 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G022082F02LogDown - (1 : Rat)) / (q11EdgeS004G022082F02LogDown + (1 : Rat))) = N3.frac (91397728611) (641153542499) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G022082F02LogDown = ((q11EdgeS004G022082F02LogDown - (1 : Rat)) / (q11EdgeS004G022082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G022082F02LogDown = N3.frac (91397728611) (641153542499) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G022082F02LogY = N3.frac (91397728611) (641153542499) := rfl
  have hInt23 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91397728611 : Int) * 641153542499 = (91397728611 : Int) * 641153542499 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G022082F02LogDown = q11EdgeS004G022082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G022082F02LogH0 : Rat := ((650056582654725019863435912937861375017678324982121264188777061227165142284731944751424893241825480327551558107380639156 : Rat) / 645629180876634078388199174641565098077363590920807151752199098570227202241118042656140614209441629286373406898520375055)
def q11EdgeS004G022082F02LogH1 : Rat := ((1590008273113630876788195951635551343289210892562807052965773774460758066678664314337357064871543 : Rat) / 4711729108430175685345312716637659974034205824131577045123584657574948026180882995968972198900165)
def q11EdgeS004G022082F02LogH2 : Rat := ((775395520232920197679686549816586925932552234666281242801297171615670176 : Rat) / 3820629868385745164595856235912455427138113085293739579705444721987225055)
def q11EdgeS004G022082F02LogH3 : Rat := ((1888703007500594820643644420046897293544453748711 : Rat) / 13011845857893912955648322122305223112304196410077)
def q11EdgeS004G022082F02LogH4 : Rat := ((4597038418806437062718900 : Rat) / 40696708640842682917335099)
def q11EdgeS004G022082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082F02LogP1 : Rat := ((8353544795250007989321 : Rat) / 411077865059016999165001)
def q11EdgeS004G022082F02LogP2 : Rat := ((69781710646248497900864214263114329250041041 : Rat) / 168985011141479389034393793796171728731223330001)
def q11EdgeS004G022082F02LogP3 : Rat := ((582924645772611211086381089531315016992760334693277933517139723161 : Rat) / 69465997607013548447197386107499189584329328823522537812826267672495001)
def q11EdgeS004G022082F02LogP4 : Rat := ((4869487140716750954544551737296314389945290996222902762310767993112550512873500184363681 : Rat) / 28555933990485913244517046767500969539601247418979254818930816106514836522308381793751346660001)
def q11EdgeS004G022082F02LogP5 : Rat := ((40677478959871258194721982057629425291967794901672294971050171066453354071694399088696318911706681690628250601 : Rat) / 11738712379575165061603621357119365419588428925832857304585438155822312768020328048293465712898938714297698307245825001)
def q11EdgeS004G022082F02LogP6 : Rat := ((339801142649124257488025605395874562715386699373461788225974037562194888188031897664132683376289716833759397505934105697035719831921 : Rat) / 4825524823537612039250184561960808957198391900930151631543595802088182439210665888648875140151128253420503883853534105073565930232060369990001)
theorem q11EdgeS004G022082F02LogH6_exact : hsum (q11EdgeS004G022082F02LogY ^ 2) 6 0 = q11EdgeS004G022082F02LogH6 := by
  have hBridge1 : q11EdgeS004G022082F02LogY = N3.frac (91397728611) (641153542499) := rfl
  have hInt2 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91397728611 : Int) * (91397728611 : Int) * (411077865059016999165001 : Int) = (8353544795250007989321 : Int) * 641153542499 * 641153542499 := rfl
  have hBridge6 : (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) = N3.frac (8353544795250007989321) (411077865059016999165001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F02LogY ^ 2) = (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) := pow_two q11EdgeS004G022082F02LogY
  have hBridge8 : (q11EdgeS004G022082F02LogY ^ 2) = N3.frac (8353544795250007989321) (411077865059016999165001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G022082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G022082F02LogH5_exact : hsum (q11EdgeS004G022082F02LogY ^ 2) 5 1 = q11EdgeS004G022082F02LogH5 := by
  have hBridge1 : q11EdgeS004G022082F02LogY = N3.frac (91397728611) (641153542499) := rfl
  have hInt2 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91397728611 : Int) * (91397728611 : Int) * (411077865059016999165001 : Int) = (8353544795250007989321 : Int) * 641153542499 * 641153542499 := rfl
  have hBridge6 : (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) = N3.frac (8353544795250007989321) (411077865059016999165001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F02LogY ^ 2) = (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) := pow_two q11EdgeS004G022082F02LogY
  have hBridge8 : (q11EdgeS004G022082F02LogY ^ 2) = N3.frac (8353544795250007989321) (411077865059016999165001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8353544795250007989321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 411077865059016999165001 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G022082F02LogY ^ 2) * q11EdgeS004G022082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082F02LogY ^ 2) * q11EdgeS004G022082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082F02LogY ^ 2) * q11EdgeS004G022082F02LogH6)) = q11EdgeS004G022082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F02LogY ^ 2) 5 0 q11EdgeS004G022082F02LogH6 q11EdgeS004G022082F02LogH5 q11EdgeS004G022082F02LogH6_exact hBridge32
theorem q11EdgeS004G022082F02LogH4_exact : hsum (q11EdgeS004G022082F02LogY ^ 2) 4 2 = q11EdgeS004G022082F02LogH4 := by
  have hBridge1 : q11EdgeS004G022082F02LogY = N3.frac (91397728611) (641153542499) := rfl
  have hInt2 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91397728611 : Int) * (91397728611 : Int) * (411077865059016999165001 : Int) = (8353544795250007989321 : Int) * 641153542499 * 641153542499 := rfl
  have hBridge6 : (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) = N3.frac (8353544795250007989321) (411077865059016999165001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F02LogY ^ 2) = (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) := pow_two q11EdgeS004G022082F02LogY
  have hBridge8 : (q11EdgeS004G022082F02LogY ^ 2) = N3.frac (8353544795250007989321) (411077865059016999165001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F02LogH4 = N3.frac (4597038418806437062718900) (40696708640842682917335099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4521856515649186990815011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8353544795250007989321 : Int) * (1 : Int) * (4521856515649186990815011 : Int) = (8353544795250007989321 : Int) * 411077865059016999165001 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G022082F02LogY ^ 2) * q11EdgeS004G022082F02LogH5) = N3.frac (8353544795250007989321) (4521856515649186990815011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4521856515649186990815011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40696708640842682917335099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4521856515649186990815011 + (8353544795250007989321 : Int) * 9) * (40696708640842682917335099 : Int) = (4597038418806437062718900 : Int) * 9 * 4521856515649186990815011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082F02LogY ^ 2) * q11EdgeS004G022082F02LogH5)) = N3.frac (4597038418806437062718900) (40696708640842682917335099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40696708640842682917335099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40696708640842682917335099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4597038418806437062718900 : Int) * 40696708640842682917335099 = (4597038418806437062718900 : Int) * 40696708640842682917335099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082F02LogY ^ 2) * q11EdgeS004G022082F02LogH5)) = q11EdgeS004G022082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F02LogY ^ 2) 4 1 q11EdgeS004G022082F02LogH5 q11EdgeS004G022082F02LogH4 q11EdgeS004G022082F02LogH5_exact hBridge32
theorem q11EdgeS004G022082F02LogH3_exact : hsum (q11EdgeS004G022082F02LogY ^ 2) 3 3 = q11EdgeS004G022082F02LogH3 := by
  have hBridge1 : q11EdgeS004G022082F02LogY = N3.frac (91397728611) (641153542499) := rfl
  have hInt2 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91397728611 : Int) * (91397728611 : Int) * (411077865059016999165001 : Int) = (8353544795250007989321 : Int) * 641153542499 * 641153542499 := rfl
  have hBridge6 : (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) = N3.frac (8353544795250007989321) (411077865059016999165001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F02LogY ^ 2) = (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) := pow_two q11EdgeS004G022082F02LogY
  have hBridge8 : (q11EdgeS004G022082F02LogY ^ 2) = N3.frac (8353544795250007989321) (411077865059016999165001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F02LogH3 = N3.frac (1888703007500594820643644420046897293544453748711) (13011845857893912955648322122305223112304196410077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F02LogH4 = N3.frac (4597038418806437062718900) (40696708640842682917335099) := rfl
  have hInt19 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40696708640842682917335099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1858835122556273279378331731757889016043456630011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8353544795250007989321 : Int) * (4597038418806437062718900 : Int) * (1858835122556273279378331731757889016043456630011 : Int) = (4266840706331648752187526898429753928713874100 : Int) * 411077865059016999165001 * 40696708640842682917335099 := rfl
  have hBridge23 : ((q11EdgeS004G022082F02LogY ^ 2) * q11EdgeS004G022082F02LogH4) = N3.frac (4266840706331648752187526898429753928713874100) (1858835122556273279378331731757889016043456630011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1858835122556273279378331731757889016043456630011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13011845857893912955648322122305223112304196410077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1858835122556273279378331731757889016043456630011 + (4266840706331648752187526898429753928713874100 : Int) * 7) * (13011845857893912955648322122305223112304196410077 : Int) = (1888703007500594820643644420046897293544453748711 : Int) * 7 * 1858835122556273279378331731757889016043456630011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082F02LogY ^ 2) * q11EdgeS004G022082F02LogH4)) = N3.frac (1888703007500594820643644420046897293544453748711) (13011845857893912955648322122305223112304196410077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13011845857893912955648322122305223112304196410077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13011845857893912955648322122305223112304196410077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1888703007500594820643644420046897293544453748711 : Int) * 13011845857893912955648322122305223112304196410077 = (1888703007500594820643644420046897293544453748711 : Int) * 13011845857893912955648322122305223112304196410077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082F02LogY ^ 2) * q11EdgeS004G022082F02LogH4)) = q11EdgeS004G022082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F02LogY ^ 2) 3 2 q11EdgeS004G022082F02LogH4 q11EdgeS004G022082F02LogH3 q11EdgeS004G022082F02LogH4_exact hBridge32
theorem q11EdgeS004G022082F02LogH2_exact : hsum (q11EdgeS004G022082F02LogY ^ 2) 2 4 = q11EdgeS004G022082F02LogH2 := by
  have hBridge1 : q11EdgeS004G022082F02LogY = N3.frac (91397728611) (641153542499) := rfl
  have hInt2 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91397728611 : Int) * (91397728611 : Int) * (411077865059016999165001 : Int) = (8353544795250007989321 : Int) * 641153542499 * 641153542499 := rfl
  have hBridge6 : (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) = N3.frac (8353544795250007989321) (411077865059016999165001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F02LogY ^ 2) = (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) := pow_two q11EdgeS004G022082F02LogY
  have hBridge8 : (q11EdgeS004G022082F02LogY ^ 2) = N3.frac (8353544795250007989321) (411077865059016999165001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F02LogH2 = N3.frac (775395520232920197679686549816586925932552234666281242801297171615670176) (3820629868385745164595856235912455427138113085293739579705444721987225055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F02LogH3 = N3.frac (1888703007500594820643644420046897293544453748711) (13011845857893912955648322122305223112304196410077) := rfl
  have hInt19 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13011845857893912955648322122305223112304196410077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (764125973677149032919171247182491085427622617058747915941088944397445011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8353544795250007989321 : Int) * (1888703007500594820643644420046897293544453748711 : Int) * (764125973677149032919171247182491085427622617058747915941088944397445011 : Int) = (2253909311154232952103060526819168100985923521506665372041645443645033 : Int) * 411077865059016999165001 * 13011845857893912955648322122305223112304196410077 := rfl
  have hBridge23 : ((q11EdgeS004G022082F02LogY ^ 2) * q11EdgeS004G022082F02LogH3) = N3.frac (2253909311154232952103060526819168100985923521506665372041645443645033) (764125973677149032919171247182491085427622617058747915941088944397445011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (764125973677149032919171247182491085427622617058747915941088944397445011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3820629868385745164595856235912455427138113085293739579705444721987225055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 764125973677149032919171247182491085427622617058747915941088944397445011 + (2253909311154232952103060526819168100985923521506665372041645443645033 : Int) * 5) * (3820629868385745164595856235912455427138113085293739579705444721987225055 : Int) = (775395520232920197679686549816586925932552234666281242801297171615670176 : Int) * 5 * 764125973677149032919171247182491085427622617058747915941088944397445011 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082F02LogY ^ 2) * q11EdgeS004G022082F02LogH3)) = N3.frac (775395520232920197679686549816586925932552234666281242801297171615670176) (3820629868385745164595856235912455427138113085293739579705444721987225055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3820629868385745164595856235912455427138113085293739579705444721987225055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3820629868385745164595856235912455427138113085293739579705444721987225055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (775395520232920197679686549816586925932552234666281242801297171615670176 : Int) * 3820629868385745164595856235912455427138113085293739579705444721987225055 = (775395520232920197679686549816586925932552234666281242801297171615670176 : Int) * 3820629868385745164595856235912455427138113085293739579705444721987225055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082F02LogY ^ 2) * q11EdgeS004G022082F02LogH3)) = q11EdgeS004G022082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F02LogY ^ 2) 2 3 q11EdgeS004G022082F02LogH3 q11EdgeS004G022082F02LogH2 q11EdgeS004G022082F02LogH3_exact hBridge32
theorem q11EdgeS004G022082F02LogH1_exact : hsum (q11EdgeS004G022082F02LogY ^ 2) 1 5 = q11EdgeS004G022082F02LogH1 := by
  have hBridge1 : q11EdgeS004G022082F02LogY = N3.frac (91397728611) (641153542499) := rfl
  have hInt2 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91397728611 : Int) * (91397728611 : Int) * (411077865059016999165001 : Int) = (8353544795250007989321 : Int) * 641153542499 * 641153542499 := rfl
  have hBridge6 : (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) = N3.frac (8353544795250007989321) (411077865059016999165001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F02LogY ^ 2) = (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) := pow_two q11EdgeS004G022082F02LogY
  have hBridge8 : (q11EdgeS004G022082F02LogY ^ 2) = N3.frac (8353544795250007989321) (411077865059016999165001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F02LogH1 = N3.frac (1590008273113630876788195951635551343289210892562807052965773774460758066678664314337357064871543) (4711729108430175685345312716637659974034205824131577045123584657574948026180882995968972198900165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F02LogH2 = N3.frac (775395520232920197679686549816586925932552234666281242801297171615670176) (3820629868385745164595856235912455427138113085293739579705444721987225055) := rfl
  have hInt19 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3820629868385745164595856235912455427138113085293739579705444721987225055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1570576369476725228448437572212553324678068608043859015041194885858316008726960998656324066300055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8353544795250007989321 : Int) * (775395520232920197679686549816586925932552234666281242801297171615670176 : Int) * (1570576369476725228448437572212553324678068608043859015041194885858316008726960998656324066300055 : Int) = (6477301212301882779919459807666006203714094839649345974859629534147352650567771893677666190496 : Int) * 411077865059016999165001 * 3820629868385745164595856235912455427138113085293739579705444721987225055 := rfl
  have hBridge23 : ((q11EdgeS004G022082F02LogY ^ 2) * q11EdgeS004G022082F02LogH2) = N3.frac (6477301212301882779919459807666006203714094839649345974859629534147352650567771893677666190496) (1570576369476725228448437572212553324678068608043859015041194885858316008726960998656324066300055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1570576369476725228448437572212553324678068608043859015041194885858316008726960998656324066300055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4711729108430175685345312716637659974034205824131577045123584657574948026180882995968972198900165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1570576369476725228448437572212553324678068608043859015041194885858316008726960998656324066300055 + (6477301212301882779919459807666006203714094839649345974859629534147352650567771893677666190496 : Int) * 3) * (4711729108430175685345312716637659974034205824131577045123584657574948026180882995968972198900165 : Int) = (1590008273113630876788195951635551343289210892562807052965773774460758066678664314337357064871543 : Int) * 3 * 1570576369476725228448437572212553324678068608043859015041194885858316008726960998656324066300055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082F02LogY ^ 2) * q11EdgeS004G022082F02LogH2)) = N3.frac (1590008273113630876788195951635551343289210892562807052965773774460758066678664314337357064871543) (4711729108430175685345312716637659974034205824131577045123584657574948026180882995968972198900165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4711729108430175685345312716637659974034205824131577045123584657574948026180882995968972198900165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4711729108430175685345312716637659974034205824131577045123584657574948026180882995968972198900165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1590008273113630876788195951635551343289210892562807052965773774460758066678664314337357064871543 : Int) * 4711729108430175685345312716637659974034205824131577045123584657574948026180882995968972198900165 = (1590008273113630876788195951635551343289210892562807052965773774460758066678664314337357064871543 : Int) * 4711729108430175685345312716637659974034205824131577045123584657574948026180882995968972198900165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082F02LogY ^ 2) * q11EdgeS004G022082F02LogH2)) = q11EdgeS004G022082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F02LogY ^ 2) 1 4 q11EdgeS004G022082F02LogH2 q11EdgeS004G022082F02LogH1 q11EdgeS004G022082F02LogH2_exact hBridge32
theorem q11EdgeS004G022082F02LogH0_exact : hsum (q11EdgeS004G022082F02LogY ^ 2) 0 6 = q11EdgeS004G022082F02LogH0 := by
  have hBridge1 : q11EdgeS004G022082F02LogY = N3.frac (91397728611) (641153542499) := rfl
  have hInt2 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91397728611 : Int) * (91397728611 : Int) * (411077865059016999165001 : Int) = (8353544795250007989321 : Int) * 641153542499 * 641153542499 := rfl
  have hBridge6 : (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) = N3.frac (8353544795250007989321) (411077865059016999165001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F02LogY ^ 2) = (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) := pow_two q11EdgeS004G022082F02LogY
  have hBridge8 : (q11EdgeS004G022082F02LogY ^ 2) = N3.frac (8353544795250007989321) (411077865059016999165001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F02LogH0 = N3.frac (650056582654725019863435912937861375017678324982121264188777061227165142284731944751424893241825480327551558107380639156) (645629180876634078388199174641565098077363590920807151752199098570227202241118042656140614209441629286373406898520375055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F02LogH1 = N3.frac (1590008273113630876788195951635551343289210892562807052965773774460758066678664314337357064871543) (4711729108430175685345312716637659974034205824131577045123584657574948026180882995968972198900165) := rfl
  have hInt19 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4711729108430175685345312716637659974034205824131577045123584657574948026180882995968972198900165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (645629180876634078388199174641565098077363590920807151752199098570227202241118042656140614209441629286373406898520375055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8353544795250007989321 : Int) * (1590008273113630876788195951635551343289210892562807052965773774460758066678664314337357064871543 : Int) * (645629180876634078388199174641565098077363590920807151752199098570227202241118042656140614209441629286373406898520375055 : Int) = (4427401778090941475236738296296276940314734061314112436577962656937940043613902095284279032383851041178151208860264101 : Int) * 411077865059016999165001 * 4711729108430175685345312716637659974034205824131577045123584657574948026180882995968972198900165 := rfl
  have hBridge23 : ((q11EdgeS004G022082F02LogY ^ 2) * q11EdgeS004G022082F02LogH1) = N3.frac (4427401778090941475236738296296276940314734061314112436577962656937940043613902095284279032383851041178151208860264101) (645629180876634078388199174641565098077363590920807151752199098570227202241118042656140614209441629286373406898520375055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (645629180876634078388199174641565098077363590920807151752199098570227202241118042656140614209441629286373406898520375055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (645629180876634078388199174641565098077363590920807151752199098570227202241118042656140614209441629286373406898520375055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 645629180876634078388199174641565098077363590920807151752199098570227202241118042656140614209441629286373406898520375055 + (4427401778090941475236738296296276940314734061314112436577962656937940043613902095284279032383851041178151208860264101 : Int) * 1) * (645629180876634078388199174641565098077363590920807151752199098570227202241118042656140614209441629286373406898520375055 : Int) = (650056582654725019863435912937861375017678324982121264188777061227165142284731944751424893241825480327551558107380639156 : Int) * 1 * 645629180876634078388199174641565098077363590920807151752199098570227202241118042656140614209441629286373406898520375055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082F02LogY ^ 2) * q11EdgeS004G022082F02LogH1)) = N3.frac (650056582654725019863435912937861375017678324982121264188777061227165142284731944751424893241825480327551558107380639156) (645629180876634078388199174641565098077363590920807151752199098570227202241118042656140614209441629286373406898520375055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (645629180876634078388199174641565098077363590920807151752199098570227202241118042656140614209441629286373406898520375055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (645629180876634078388199174641565098077363590920807151752199098570227202241118042656140614209441629286373406898520375055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (650056582654725019863435912937861375017678324982121264188777061227165142284731944751424893241825480327551558107380639156 : Int) * 645629180876634078388199174641565098077363590920807151752199098570227202241118042656140614209441629286373406898520375055 = (650056582654725019863435912937861375017678324982121264188777061227165142284731944751424893241825480327551558107380639156 : Int) * 645629180876634078388199174641565098077363590920807151752199098570227202241118042656140614209441629286373406898520375055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082F02LogY ^ 2) * q11EdgeS004G022082F02LogH1)) = q11EdgeS004G022082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F02LogY ^ 2) 0 5 q11EdgeS004G022082F02LogH1 q11EdgeS004G022082F02LogH0 q11EdgeS004G022082F02LogH1_exact hBridge32
theorem q11EdgeS004G022082F02LogP0_exact : (q11EdgeS004G022082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G022082F02LogP0 := by
  have hBridge1 : q11EdgeS004G022082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G022082F02LogP1_exact : (q11EdgeS004G022082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G022082F02LogP1 := by
  have hBridge1 : q11EdgeS004G022082F02LogP1 = N3.frac (8353544795250007989321) (411077865059016999165001) := rfl
  have hBridge2 : q11EdgeS004G022082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082F02LogY = N3.frac (91397728611) (641153542499) := rfl
  have hInt4 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91397728611 : Int) * (91397728611 : Int) * (411077865059016999165001 : Int) = (8353544795250007989321 : Int) * 641153542499 * 641153542499 := rfl
  have hBridge8 : (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) = N3.frac (8353544795250007989321) (411077865059016999165001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F02LogY ^ 2) = (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) := pow_two q11EdgeS004G022082F02LogY
  have hBridge10 : (q11EdgeS004G022082F02LogY ^ 2) = N3.frac (8353544795250007989321) (411077865059016999165001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8353544795250007989321 : Int) * (411077865059016999165001 : Int) = (8353544795250007989321 : Int) * 1 * 411077865059016999165001 := rfl
  have hBridge15 : (q11EdgeS004G022082F02LogP0 * (q11EdgeS004G022082F02LogY ^ 2)) = N3.frac (8353544795250007989321) (411077865059016999165001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8353544795250007989321 : Int) * 411077865059016999165001 = (8353544795250007989321 : Int) * 411077865059016999165001 := rfl
  have hBridge19 : (q11EdgeS004G022082F02LogP0 * (q11EdgeS004G022082F02LogY ^ 2)) = q11EdgeS004G022082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F02LogY ^ 2) 0 q11EdgeS004G022082F02LogP0 q11EdgeS004G022082F02LogP1 q11EdgeS004G022082F02LogP0_exact hBridge19
theorem q11EdgeS004G022082F02LogP2_exact : (q11EdgeS004G022082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G022082F02LogP2 := by
  have hBridge1 : q11EdgeS004G022082F02LogP2 = N3.frac (69781710646248497900864214263114329250041041) (168985011141479389034393793796171728731223330001) := rfl
  have hBridge2 : q11EdgeS004G022082F02LogP1 = N3.frac (8353544795250007989321) (411077865059016999165001) := rfl
  have hBridge3 : q11EdgeS004G022082F02LogY = N3.frac (91397728611) (641153542499) := rfl
  have hInt4 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91397728611 : Int) * (91397728611 : Int) * (411077865059016999165001 : Int) = (8353544795250007989321 : Int) * 641153542499 * 641153542499 := rfl
  have hBridge8 : (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) = N3.frac (8353544795250007989321) (411077865059016999165001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F02LogY ^ 2) = (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) := pow_two q11EdgeS004G022082F02LogY
  have hBridge10 : (q11EdgeS004G022082F02LogY ^ 2) = N3.frac (8353544795250007989321) (411077865059016999165001) := hBridge9.trans hBridge8
  have hInt11 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (168985011141479389034393793796171728731223330001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8353544795250007989321 : Int) * (8353544795250007989321 : Int) * (168985011141479389034393793796171728731223330001 : Int) = (69781710646248497900864214263114329250041041 : Int) * 411077865059016999165001 * 411077865059016999165001 := rfl
  have hBridge15 : (q11EdgeS004G022082F02LogP1 * (q11EdgeS004G022082F02LogY ^ 2)) = N3.frac (69781710646248497900864214263114329250041041) (168985011141479389034393793796171728731223330001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (168985011141479389034393793796171728731223330001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (168985011141479389034393793796171728731223330001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69781710646248497900864214263114329250041041 : Int) * 168985011141479389034393793796171728731223330001 = (69781710646248497900864214263114329250041041 : Int) * 168985011141479389034393793796171728731223330001 := rfl
  have hBridge19 : (q11EdgeS004G022082F02LogP1 * (q11EdgeS004G022082F02LogY ^ 2)) = q11EdgeS004G022082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F02LogY ^ 2) 1 q11EdgeS004G022082F02LogP1 q11EdgeS004G022082F02LogP2 q11EdgeS004G022082F02LogP1_exact hBridge19
theorem q11EdgeS004G022082F02LogP3_exact : (q11EdgeS004G022082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G022082F02LogP3 := by
  have hBridge1 : q11EdgeS004G022082F02LogP3 = N3.frac (582924645772611211086381089531315016992760334693277933517139723161) (69465997607013548447197386107499189584329328823522537812826267672495001) := rfl
  have hBridge2 : q11EdgeS004G022082F02LogP2 = N3.frac (69781710646248497900864214263114329250041041) (168985011141479389034393793796171728731223330001) := rfl
  have hBridge3 : q11EdgeS004G022082F02LogY = N3.frac (91397728611) (641153542499) := rfl
  have hInt4 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91397728611 : Int) * (91397728611 : Int) * (411077865059016999165001 : Int) = (8353544795250007989321 : Int) * 641153542499 * 641153542499 := rfl
  have hBridge8 : (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) = N3.frac (8353544795250007989321) (411077865059016999165001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F02LogY ^ 2) = (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) := pow_two q11EdgeS004G022082F02LogY
  have hBridge10 : (q11EdgeS004G022082F02LogY ^ 2) = N3.frac (8353544795250007989321) (411077865059016999165001) := hBridge9.trans hBridge8
  have hInt11 : (168985011141479389034393793796171728731223330001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69465997607013548447197386107499189584329328823522537812826267672495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69781710646248497900864214263114329250041041 : Int) * (8353544795250007989321 : Int) * (69465997607013548447197386107499189584329328823522537812826267672495001 : Int) = (582924645772611211086381089531315016992760334693277933517139723161 : Int) * 168985011141479389034393793796171728731223330001 * 411077865059016999165001 := rfl
  have hBridge15 : (q11EdgeS004G022082F02LogP2 * (q11EdgeS004G022082F02LogY ^ 2)) = N3.frac (582924645772611211086381089531315016992760334693277933517139723161) (69465997607013548447197386107499189584329328823522537812826267672495001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (69465997607013548447197386107499189584329328823522537812826267672495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (69465997607013548447197386107499189584329328823522537812826267672495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (582924645772611211086381089531315016992760334693277933517139723161 : Int) * 69465997607013548447197386107499189584329328823522537812826267672495001 = (582924645772611211086381089531315016992760334693277933517139723161 : Int) * 69465997607013548447197386107499189584329328823522537812826267672495001 := rfl
  have hBridge19 : (q11EdgeS004G022082F02LogP2 * (q11EdgeS004G022082F02LogY ^ 2)) = q11EdgeS004G022082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F02LogY ^ 2) 2 q11EdgeS004G022082F02LogP2 q11EdgeS004G022082F02LogP3 q11EdgeS004G022082F02LogP2_exact hBridge19
theorem q11EdgeS004G022082F02LogP4_exact : (q11EdgeS004G022082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G022082F02LogP4 := by
  have hBridge1 : q11EdgeS004G022082F02LogP4 = N3.frac (4869487140716750954544551737296314389945290996222902762310767993112550512873500184363681) (28555933990485913244517046767500969539601247418979254818930816106514836522308381793751346660001) := rfl
  have hBridge2 : q11EdgeS004G022082F02LogP3 = N3.frac (582924645772611211086381089531315016992760334693277933517139723161) (69465997607013548447197386107499189584329328823522537812826267672495001) := rfl
  have hBridge3 : q11EdgeS004G022082F02LogY = N3.frac (91397728611) (641153542499) := rfl
  have hInt4 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91397728611 : Int) * (91397728611 : Int) * (411077865059016999165001 : Int) = (8353544795250007989321 : Int) * 641153542499 * 641153542499 := rfl
  have hBridge8 : (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) = N3.frac (8353544795250007989321) (411077865059016999165001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F02LogY ^ 2) = (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) := pow_two q11EdgeS004G022082F02LogY
  have hBridge10 : (q11EdgeS004G022082F02LogY ^ 2) = N3.frac (8353544795250007989321) (411077865059016999165001) := hBridge9.trans hBridge8
  have hInt11 : (69465997607013548447197386107499189584329328823522537812826267672495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28555933990485913244517046767500969539601247418979254818930816106514836522308381793751346660001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (582924645772611211086381089531315016992760334693277933517139723161 : Int) * (8353544795250007989321 : Int) * (28555933990485913244517046767500969539601247418979254818930816106514836522308381793751346660001 : Int) = (4869487140716750954544551737296314389945290996222902762310767993112550512873500184363681 : Int) * 69465997607013548447197386107499189584329328823522537812826267672495001 * 411077865059016999165001 := rfl
  have hBridge15 : (q11EdgeS004G022082F02LogP3 * (q11EdgeS004G022082F02LogY ^ 2)) = N3.frac (4869487140716750954544551737296314389945290996222902762310767993112550512873500184363681) (28555933990485913244517046767500969539601247418979254818930816106514836522308381793751346660001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28555933990485913244517046767500969539601247418979254818930816106514836522308381793751346660001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28555933990485913244517046767500969539601247418979254818930816106514836522308381793751346660001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4869487140716750954544551737296314389945290996222902762310767993112550512873500184363681 : Int) * 28555933990485913244517046767500969539601247418979254818930816106514836522308381793751346660001 = (4869487140716750954544551737296314389945290996222902762310767993112550512873500184363681 : Int) * 28555933990485913244517046767500969539601247418979254818930816106514836522308381793751346660001 := rfl
  have hBridge19 : (q11EdgeS004G022082F02LogP3 * (q11EdgeS004G022082F02LogY ^ 2)) = q11EdgeS004G022082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F02LogY ^ 2) 3 q11EdgeS004G022082F02LogP3 q11EdgeS004G022082F02LogP4 q11EdgeS004G022082F02LogP3_exact hBridge19
theorem q11EdgeS004G022082F02LogP5_exact : (q11EdgeS004G022082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G022082F02LogP5 := by
  have hBridge1 : q11EdgeS004G022082F02LogP5 = N3.frac (40677478959871258194721982057629425291967794901672294971050171066453354071694399088696318911706681690628250601) (11738712379575165061603621357119365419588428925832857304585438155822312768020328048293465712898938714297698307245825001) := rfl
  have hBridge2 : q11EdgeS004G022082F02LogP4 = N3.frac (4869487140716750954544551737296314389945290996222902762310767993112550512873500184363681) (28555933990485913244517046767500969539601247418979254818930816106514836522308381793751346660001) := rfl
  have hBridge3 : q11EdgeS004G022082F02LogY = N3.frac (91397728611) (641153542499) := rfl
  have hInt4 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91397728611 : Int) * (91397728611 : Int) * (411077865059016999165001 : Int) = (8353544795250007989321 : Int) * 641153542499 * 641153542499 := rfl
  have hBridge8 : (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) = N3.frac (8353544795250007989321) (411077865059016999165001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F02LogY ^ 2) = (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) := pow_two q11EdgeS004G022082F02LogY
  have hBridge10 : (q11EdgeS004G022082F02LogY ^ 2) = N3.frac (8353544795250007989321) (411077865059016999165001) := hBridge9.trans hBridge8
  have hInt11 : (28555933990485913244517046767500969539601247418979254818930816106514836522308381793751346660001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11738712379575165061603621357119365419588428925832857304585438155822312768020328048293465712898938714297698307245825001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4869487140716750954544551737296314389945290996222902762310767993112550512873500184363681 : Int) * (8353544795250007989321 : Int) * (11738712379575165061603621357119365419588428925832857304585438155822312768020328048293465712898938714297698307245825001 : Int) = (40677478959871258194721982057629425291967794901672294971050171066453354071694399088696318911706681690628250601 : Int) * 28555933990485913244517046767500969539601247418979254818930816106514836522308381793751346660001 * 411077865059016999165001 := rfl
  have hBridge15 : (q11EdgeS004G022082F02LogP4 * (q11EdgeS004G022082F02LogY ^ 2)) = N3.frac (40677478959871258194721982057629425291967794901672294971050171066453354071694399088696318911706681690628250601) (11738712379575165061603621357119365419588428925832857304585438155822312768020328048293465712898938714297698307245825001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11738712379575165061603621357119365419588428925832857304585438155822312768020328048293465712898938714297698307245825001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11738712379575165061603621357119365419588428925832857304585438155822312768020328048293465712898938714297698307245825001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40677478959871258194721982057629425291967794901672294971050171066453354071694399088696318911706681690628250601 : Int) * 11738712379575165061603621357119365419588428925832857304585438155822312768020328048293465712898938714297698307245825001 = (40677478959871258194721982057629425291967794901672294971050171066453354071694399088696318911706681690628250601 : Int) * 11738712379575165061603621357119365419588428925832857304585438155822312768020328048293465712898938714297698307245825001 := rfl
  have hBridge19 : (q11EdgeS004G022082F02LogP4 * (q11EdgeS004G022082F02LogY ^ 2)) = q11EdgeS004G022082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F02LogY ^ 2) 4 q11EdgeS004G022082F02LogP4 q11EdgeS004G022082F02LogP5 q11EdgeS004G022082F02LogP4_exact hBridge19
theorem q11EdgeS004G022082F02LogP6_exact : (q11EdgeS004G022082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G022082F02LogP6 := by
  have hBridge1 : q11EdgeS004G022082F02LogP6 = N3.frac (339801142649124257488025605395874562715386699373461788225974037562194888188031897664132683376289716833759397505934105697035719831921) (4825524823537612039250184561960808957198391900930151631543595802088182439210665888648875140151128253420503883853534105073565930232060369990001) := rfl
  have hBridge2 : q11EdgeS004G022082F02LogP5 = N3.frac (40677478959871258194721982057629425291967794901672294971050171066453354071694399088696318911706681690628250601) (11738712379575165061603621357119365419588428925832857304585438155822312768020328048293465712898938714297698307245825001) := rfl
  have hBridge3 : q11EdgeS004G022082F02LogY = N3.frac (91397728611) (641153542499) := rfl
  have hInt4 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91397728611 : Int) * (91397728611 : Int) * (411077865059016999165001 : Int) = (8353544795250007989321 : Int) * 641153542499 * 641153542499 := rfl
  have hBridge8 : (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) = N3.frac (8353544795250007989321) (411077865059016999165001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F02LogY ^ 2) = (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) := pow_two q11EdgeS004G022082F02LogY
  have hBridge10 : (q11EdgeS004G022082F02LogY ^ 2) = N3.frac (8353544795250007989321) (411077865059016999165001) := hBridge9.trans hBridge8
  have hInt11 : (11738712379575165061603621357119365419588428925832857304585438155822312768020328048293465712898938714297698307245825001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4825524823537612039250184561960808957198391900930151631543595802088182439210665888648875140151128253420503883853534105073565930232060369990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40677478959871258194721982057629425291967794901672294971050171066453354071694399088696318911706681690628250601 : Int) * (8353544795250007989321 : Int) * (4825524823537612039250184561960808957198391900930151631543595802088182439210665888648875140151128253420503883853534105073565930232060369990001 : Int) = (339801142649124257488025605395874562715386699373461788225974037562194888188031897664132683376289716833759397505934105697035719831921 : Int) * 11738712379575165061603621357119365419588428925832857304585438155822312768020328048293465712898938714297698307245825001 * 411077865059016999165001 := rfl
  have hBridge15 : (q11EdgeS004G022082F02LogP5 * (q11EdgeS004G022082F02LogY ^ 2)) = N3.frac (339801142649124257488025605395874562715386699373461788225974037562194888188031897664132683376289716833759397505934105697035719831921) (4825524823537612039250184561960808957198391900930151631543595802088182439210665888648875140151128253420503883853534105073565930232060369990001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4825524823537612039250184561960808957198391900930151631543595802088182439210665888648875140151128253420503883853534105073565930232060369990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4825524823537612039250184561960808957198391900930151631543595802088182439210665888648875140151128253420503883853534105073565930232060369990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (339801142649124257488025605395874562715386699373461788225974037562194888188031897664132683376289716833759397505934105697035719831921 : Int) * 4825524823537612039250184561960808957198391900930151631543595802088182439210665888648875140151128253420503883853534105073565930232060369990001 = (339801142649124257488025605395874562715386699373461788225974037562194888188031897664132683376289716833759397505934105697035719831921 : Int) * 4825524823537612039250184561960808957198391900930151631543595802088182439210665888648875140151128253420503883853534105073565930232060369990001 := rfl
  have hBridge19 : (q11EdgeS004G022082F02LogP5 * (q11EdgeS004G022082F02LogY ^ 2)) = q11EdgeS004G022082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F02LogY ^ 2) 5 q11EdgeS004G022082F02LogP5 q11EdgeS004G022082F02LogP6 q11EdgeS004G022082F02LogP5_exact hBridge19
def q11EdgeS004G022082F02LogPositive : QI := ⟨((3364118388477 : Rat) / 1099511627776), ((841029597131 : Rat) / 274877906944)⟩
theorem q11EdgeS004G022082F02LogPositive_exact : logPos q11EdgeS004G022082F02LogArgument q11EdgeS004G022082F02LogK = q11EdgeS004G022082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G022082F02LogArgument q11EdgeS004G022082F02LogK q11EdgeS004G022082F02LogDown q11EdgeS004G022082F02LogUp q11EdgeS004G022082F02LogY q11EdgeS004G022082F02LogH0 q11EdgeS004G022082F02LogP6 q11EdgeS004G022082F02LogPositive
    q11EdgeS004G022082F02LogDown_exact q11EdgeS004G022082F02LogUp_exact q11EdgeS004G022082F02LogY_exact q11EdgeS004G022082F02LogH0_exact q11EdgeS004G022082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F02LogDown = N3.frac (366275635555) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G022082F02LogUp = N3.frac (1465102542221) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G022082F02LogY = N3.frac (91397728611) (641153542499) := rfl
  have hBridge7 : q11EdgeS004G022082F02LogH0 = N3.frac (650056582654725019863435912937861375017678324982121264188777061227165142284731944751424893241825480327551558107380639156) (645629180876634078388199174641565098077363590920807151752199098570227202241118042656140614209441629286373406898520375055) := rfl
  have hBridge8 : q11EdgeS004G022082F02LogP6 = N3.frac (339801142649124257488025605395874562715386699373461788225974037562194888188031897664132683376289716833759397505934105697035719831921) (4825524823537612039250184561960808957198391900930151631543595802088182439210665888648875140151128253420503883853534105073565930232060369990001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (366275635555 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366275635554 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G022082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (641153542499 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641153542498 rfl
  have hInt15 : (0 : Int) * 641153542499 ≤ (91397728611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91397728611 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G022082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (645629180876634078388199174641565098077363590920807151752199098570227202241118042656140614209441629286373406898520375055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (413947436459781565653939956938627431202020040281318978714336727061855656648186545007409546135853196949720615181493903068043361962445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91397728611 : Int) * (650056582654725019863435912937861375017678324982121264188777061227165142284731944751424893241825480327551558107380639156 : Int) * (413947436459781565653939956938627431202020040281318978714336727061855656648186545007409546135853196949720615181493903068043361962445 : Int) = (59413695123270647282309899852685677660605058874012980731418078914022570295419130775272978248066013245202276694008572453655808092316 : Int) * 641153542499 * 645629180876634078388199174641565098077363590920807151752199098570227202241118042656140614209441629286373406898520375055 := rfl
  have hBridge21 : (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogH0) = N3.frac (59413695123270647282309899852685677660605058874012980731418078914022570295419130775272978248066013245202276694008572453655808092316) (413947436459781565653939956938627431202020040281318978714336727061855656648186545007409546135853196949720615181493903068043361962445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (413947436459781565653939956938627431202020040281318978714336727061855656648186545007409546135853196949720615181493903068043361962445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (413947436459781565653939956938627431202020040281318978714336727061855656648186545007409546135853196949720615181493903068043361962445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (59413695123270647282309899852685677660605058874012980731418078914022570295419130775272978248066013245202276694008572453655808092316 : Int) * (413947436459781565653939956938627431202020040281318978714336727061855656648186545007409546135853196949720615181493903068043361962445 : Int) = (118827390246541294564619799705371355321210117748025961462836157828045140590838261550545956496132026490404553388017144907311616184632 : Int) * 1 * 413947436459781565653939956938627431202020040281318978714336727061855656648186545007409546135853196949720615181493903068043361962445 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogH0)) = N3.frac (118827390246541294564619799705371355321210117748025961462836157828045140590838261550545956496132026490404553388017144907311616184632) (413947436459781565653939956938627431202020040281318978714336727061855656648186545007409546135853196949720615181493903068043361962445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4825524823537612039250184561960808957198391900930151631543595802088182439210665888648875140151128253420503883853534105073565930232060369990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3093902335028001816132367263640733224511519033627477371725401040065423472484121155851926168859430989912242679014281438728630485170519787362717770358552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91397728611 : Int) * (339801142649124257488025605395874562715386699373461788225974037562194888188031897664132683376289716833759397505934105697035719831921 : Int) * (3093902335028001816132367263640733224511519033627477371725401040065423472484121155851926168859430989912242679014281438728630485170519787362717770358552499 : Int) = (31057052617552356482707448864191120502059212783254704255856330226241408424101228920917723823921318731281979616118235654546659708370946092791731 : Int) * 641153542499 * 4825524823537612039250184561960808957198391900930151631543595802088182439210665888648875140151128253420503883853534105073565930232060369990001 := rfl
  have hBridge31 : (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogP6) = N3.frac (31057052617552356482707448864191120502059212783254704255856330226241408424101228920917723823921318731281979616118235654546659708370946092791731) (3093902335028001816132367263640733224511519033627477371725401040065423472484121155851926168859430989912242679014281438728630485170519787362717770358552499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (641153542499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (91397728611 : Int) * (91397728611 : Int) * (411077865059016999165001 : Int) = (8353544795250007989321 : Int) * 641153542499 * 641153542499 := rfl
  have hBridge36 : (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) = N3.frac (8353544795250007989321) (411077865059016999165001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G022082F02LogY ^ 2) = (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogY) := pow_two q11EdgeS004G022082F02LogY
  have hBridge38 : (q11EdgeS004G022082F02LogY ^ 2) = N3.frac (8353544795250007989321) (411077865059016999165001) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 411077865059016999165001 - (8353544795250007989321 : Int) * 1) * (411077865059016999165001 : Int) = (402724320263766991175680 : Int) * 1 * 411077865059016999165001 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G022082F02LogY ^ 2)) = N3.frac (402724320263766991175680) (411077865059016999165001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3093902335028001816132367263640733224511519033627477371725401040065423472484121155851926168859430989912242679014281438728630485170519787362717770358552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (411077865059016999165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3031030908603534694480016112836384166447923712397476375747252979278312409094963985671027577678436495949703508750066968989857455436869870831851463319224320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (402724320263766991175680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (31057052617552356482707448864191120502059212783254704255856330226241408424101228920917723823921318731281979616118235654546659708370946092791731 : Int) * 411077865059016999165001 * (3031030908603534694480016112836384166447923712397476375747252979278312409094963985671027577678436495949703508750066968989857455436869870831851463319224320 : Int) = (31057052617552356482707448864191120502059212783254704255856330226241408424101228920917723823921318731281979616118235654546659708370946092791731 : Int) * 3093902335028001816132367263640733224511519033627477371725401040065423472484121155851926168859430989912242679014281438728630485170519787362717770358552499 * (402724320263766991175680 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogP6) / ((1 : Rat) - (q11EdgeS004G022082F02LogY ^ 2))) = N3.frac (31057052617552356482707448864191120502059212783254704255856330226241408424101228920917723823921318731281979616118235654546659708370946092791731) (3031030908603534694480016112836384166447923712397476375747252979278312409094963985671027577678436495949703508750066968989857455436869870831851463319224320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3031030908603534694480016112836384166447923712397476375747252979278312409094963985671027577678436495949703508750066968989857455436869870831851463319224320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1515515454301767347240008056418192083223961856198738187873626489639156204547481992835513788839218247974851754375033484494928727718434935415925731659612160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (31057052617552356482707448864191120502059212783254704255856330226241408424101228920917723823921318731281979616118235654546659708370946092791731 : Int) * (1515515454301767347240008056418192083223961856198738187873626489639156204547481992835513788839218247974851754375033484494928727718434935415925731659612160 : Int) = (31057052617552356482707448864191120502059212783254704255856330226241408424101228920917723823921318731281979616118235654546659708370946092791731 : Int) * 1 * 3031030908603534694480016112836384166447923712397476375747252979278312409094963985671027577678436495949703508750066968989857455436869870831851463319224320 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogP6) / ((1 : Rat) - (q11EdgeS004G022082F02LogY ^ 2)))) = N3.frac (31057052617552356482707448864191120502059212783254704255856330226241408424101228920917723823921318731281979616118235654546659708370946092791731) (1515515454301767347240008056418192083223961856198738187873626489639156204547481992835513788839218247974851754375033484494928727718434935415925731659612160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS004G022082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G022082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G022082F02LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G022082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1465102542221 : Int) * 274877906944 - (366275635555 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G022082F02LogUp - q11EdgeS004G022082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1465102542220 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (366275635555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1465102542220 : Int) = (1 : Int) * 1099511627776 * (366275635555 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G022082F02LogUp - q11EdgeS004G022082F02LogDown) / q11EdgeS004G022082F02LogDown) = N3.frac (1) (1465102542220) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (413947436459781565653939956938627431202020040281318978714336727061855656648186545007409546135853196949720615181493903068043361962445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1515515454301767347240008056418192083223961856198738187873626489639156204547481992835513788839218247974851754375033484494928727718434935415925731659612160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3334133999463888163928017724120022583092716083637224013321978277206143650004460384238130335446280145544673859625073665888843200980556857915036609651146752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((118827390246541294564619799705371355321210117748025961462836157828045140590838261550545956496132026490404553388017144907311616184632 : Int) * 1515515454301767347240008056418192083223961856198738187873626489639156204547481992835513788839218247974851754375033484494928727718434935415925731659612160 - (31057052617552356482707448864191120502059212783254704255856330226241408424101228920917723823921318731281979616118235654546659708370946092791731 : Int) * 413947436459781565653939956938627431202020040281318978714336727061855656648186545007409546135853196949720615181493903068043361962445) * (3334133999463888163928017724120022583092716083637224013321978277206143650004460384238130335446280145544673859625073665888843200980556857915036609651146752 : Int) = (957093599246788852242279740497017086011451966697484884125831539909508248699176010786459429864207410386807532619973138141118748837523900000059674868421187 : Int) * 413947436459781565653939956938627431202020040281318978714336727061855656648186545007409546135853196949720615181493903068043361962445 * 1515515454301767347240008056418192083223961856198738187873626489639156204547481992835513788839218247974851754375033484494928727718434935415925731659612160 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogP6) / ((1 : Rat) - (q11EdgeS004G022082F02LogY ^ 2))))) = N3.frac (957093599246788852242279740497017086011451966697484884125831539909508248699176010786459429864207410386807532619973138141118748837523900000059674868421187) (3334133999463888163928017724120022583092716083637224013321978277206143650004460384238130335446280145544673859625073665888843200980556857915036609651146752) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G022082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3334133999463888163928017724120022583092716083637224013321978277206143650004460384238130335446280145544673859625073665888843200980556857915036609651146752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1589838981372779924358376371440898219629629175013172156010617388346740555765371505850854079936161110660874299824272950119420624246862820584791474176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((957093599246788852242279740497017086011451966697484884125831539909508248699176010786459429864207410386807532619973138141118748837523900000059674868421187 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 3334133999463888163928017724120022583092716083637224013321978277206143650004460384238130335446280145544673859625073665888843200980556857915036609651146752) * (1589838981372779924358376371440898219629629175013172156010617388346740555765371505850854079936161110660874299824272950119420624246862820584791474176000000000000000000000 : Int) = (4864347421930590628986739566148040407481653238149711015977949925923521935133055514999558775397174029277846282677660277676595769670055352010226920890340674501330140070943 : Int) * 3334133999463888163928017724120022583092716083637224013321978277206143650004460384238130335446280145544673859625073665888843200980556857915036609651146752 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogP6) / ((1 : Rat) - (q11EdgeS004G022082F02LogY ^ 2))))) + ((q11EdgeS004G022082F02LogK : Rat) * L2.lo)) = N3.frac (4864347421930590628986739566148040407481653238149711015977949925923521935133055514999558775397174029277846282677660277676595769670055352010226920890340674501330140070943) (1589838981372779924358376371440898219629629175013172156010617388346740555765371505850854079936161110660874299824272950119420624246862820584791474176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (413947436459781565653939956938627431202020040281318978714336727061855656648186545007409546135853196949720615181493903068043361962445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1515515454301767347240008056418192083223961856198738187873626489639156204547481992835513788839218247974851754375033484494928727718434935415925731659612160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (16670669997319440819640088620600112915463580418186120066609891386030718250022301921190651677231400727723369298125368329444216004902784289575183048255733760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((118827390246541294564619799705371355321210117748025961462836157828045140590838261550545956496132026490404553388017144907311616184632 : Int) * 1515515454301767347240008056418192083223961856198738187873626489639156204547481992835513788839218247974851754375033484494928727718434935415925731659612160 + (31057052617552356482707448864191120502059212783254704255856330226241408424101228920917723823921318731281979616118235654546659708370946092791731 : Int) * 413947436459781565653939956938627431202020040281318978714336727061855656648186545007409546135853196949720615181493903068043361962445) * (16670669997319440819640088620600112915463580418186120066609891386030718250022301921190651677231400727723369298125368329444216004902784289575183048255733760 : Int) = (4785467996917199418797550545104649305069464484532727101860761193176380508473191039262524185581226976060306675188069242260194928587646013584459188383524017 : Int) * 413947436459781565653939956938627431202020040281318978714336727061855656648186545007409546135853196949720615181493903068043361962445 * 1515515454301767347240008056418192083223961856198738187873626489639156204547481992835513788839218247974851754375033484494928727718434935415925731659612160 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogP6) / ((1 : Rat) - (q11EdgeS004G022082F02LogY ^ 2))))) = N3.frac (4785467996917199418797550545104649305069464484532727101860761193176380508473191039262524185581226976060306675188069242260194928587646013584459188383524017) (16670669997319440819640088620600112915463580418186120066609891386030718250022301921190651677231400727723369298125368329444216004902784289575183048255733760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (16670669997319440819640088620600112915463580418186120066609891386030718250022301921190651677231400727723369298125368329444216004902784289575183048255733760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1465102542220 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3334133999463888163928017724120022583092716083637224013321978277206143650004460384238130335446280145544673859625073665888843200980556857915036609651146752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4785467996917199418797550545104649305069464484532727101860761193176380508473191039262524185581226976060306675188069242260194928587646013584459188383524017 : Int) * 1465102542220 + (1 : Int) * 16670669997319440819640088620600112915463580418186120066609891386030718250022301921190651677231400727723369298125368329444216004902784289575183048255733760) * (3334133999463888163928017724120022583092716083637224013321978277206143650004460384238130335446280145544673859625073665888843200980556857915036609651146752 : Int) = (957093599385715583857888092820977667693699684869606112906097669231528513047038013566906841837543386992325901634677652610172128012698022303885234995359165 : Int) * 16670669997319440819640088620600112915463580418186120066609891386030718250022301921190651677231400727723369298125368329444216004902784289575183048255733760 * 1465102542220 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogP6) / ((1 : Rat) - (q11EdgeS004G022082F02LogY ^ 2))))) + ((q11EdgeS004G022082F02LogUp - q11EdgeS004G022082F02LogDown) / q11EdgeS004G022082F02LogDown)) = N3.frac (957093599385715583857888092820977667693699684869606112906097669231528513047038013566906841837543386992325901634677652610172128012698022303885234995359165) (3334133999463888163928017724120022583092716083637224013321978277206143650004460384238130335446280145544673859625073665888843200980556857915036609651146752) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G022082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3334133999463888163928017724120022583092716083637224013321978277206143650004460384238130335446280145544673859625073665888843200980556857915036609651146752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1589838981372779924358376371440898219629629175013172156010617388346740555765371505850854079936161110660874299824272950119420624246862820584791474176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((957093599385715583857888092820977667693699684869606112906097669231528513047038013566906841837543386992325901634677652610172128012698022303885234995359165 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 3334133999463888163928017724120022583092716083637224013321978277206143650004460384238130335446280145544673859625073665888843200980556857915036609651146752) * (1589838981372779924358376371440898219629629175013172156010617388346740555765371505850854079936161110660874299824272950119420624246862820584791474176000000000000000000000 : Int) = (4864347421996836056895133849596172032818281097774860418173230474809138790945676591530621848828834594722063435443167801714544413647065324090162439598979917356240106748897 : Int) * 3334133999463888163928017724120022583092716083637224013321978277206143650004460384238130335446280145544673859625073665888843200980556857915036609651146752 * 125000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogP6) / ((1 : Rat) - (q11EdgeS004G022082F02LogY ^ 2))))) + ((q11EdgeS004G022082F02LogUp - q11EdgeS004G022082F02LogDown) / q11EdgeS004G022082F02LogDown)) + ((q11EdgeS004G022082F02LogK : Rat) * L2.hi)) = N3.frac (4864347421996836056895133849596172032818281097774860418173230474809138790945676591530621848828834594722063435443167801714544413647065324090162439598979917356240106748897) (1589838981372779924358376371440898219629629175013172156010617388346740555765371505850854079936161110660874299824272950119420624246862820584791474176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1589838981372779924358376371440898219629629175013172156010617388346740555765371505850854079936161110660874299824272950119420624246862820584791474176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3364118388477 : Int) * 1589838981372779924358376371440898219629629175013172156010617388346740555765371505850854079936161110660874299824272950119420624246862820584791474176000000000000000000000 ≤ (4864347421930590628986739566148040407481653238149711015977949925923521935133055514999558775397174029277846282677660277676595769670055352010226920890340674501330140070943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1181162640222632986426649552968372687154432835708669788718905227966410857548848949813143207338534061726042575402054866004626724189798747220572746187279386572622049312768 rfl
  have hInt114 : (4864347421930590628986739566148040407481653238149711015977949925923521935133055514999558775397174029277846282677660277676595769670055352010226920890340674501330140070943 : Int) * 1099511627776 < ((3364118388477 : Int)+1) * 1589838981372779924358376371440898219629629175013172156010617388346740555765371505850854079936161110660874299824272950119420624246862820584791474176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408676341150146937931726818472525532475196339304502367291712160380329698216522556037710872597627048934831724422218084114793900057064073364218727988720613427377950687231 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogP6) / ((1 : Rat) - (q11EdgeS004G022082F02LogY ^ 2))))) + ((q11EdgeS004G022082F02LogK : Rat) * L2.lo))) = N3.frac (3364118388477) 1099511627776 := root129_rdn_cert (3364118388477 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1589838981372779924358376371440898219629629175013172156010617388346740555765371505850854079936161110660874299824272950119420624246862820584791474176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3364118388524 : Int)-1) * 1589838981372779924358376371440898219629629175013172156010617388346740555765371505850854079936161110660874299824272950119420624246862820584791474176000000000000000000000 < (4864347421996836056895133849596172032818281097774860418173230474809138790945676591530621848828834594722063435443167801714544413647065324090162439598979917356240106748897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 886187769351014074409673906467316475390339180028974742445837332414432394096390977244382136554901134549062565225861095565410731828323564775000319445514242575743762563071 rfl
  have hInt118 : (4864347421996836056895133849596172032818281097774860418173230474809138790945676591530621848828834594722063435443167801714544413647065324090162439598979917356240106748897 : Int) * 1099511627776 ≤ (3364118388524 : Int) * 1589838981372779924358376371440898219629629175013172156010617388346740555765371505850854079936161110660874299824272950119420624246862820584791474176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 703651212021765849948702464973581744239289994984197413564780055932308161668980528606471943381259976111811734598411854554009892418539255809791154730485757424256237436928 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogP6) / ((1 : Rat) - (q11EdgeS004G022082F02LogY ^ 2))))) + ((q11EdgeS004G022082F02LogUp - q11EdgeS004G022082F02LogDown) / q11EdgeS004G022082F02LogDown)) + ((q11EdgeS004G022082F02LogK : Rat) * L2.hi))) = N3.frac (3364118388524) 1099511627776 := root129_rup_cert (3364118388524 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G022082F02LogPositive.lo = N3.frac (3364118388477) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G022082F02LogPositive.hi = N3.frac (841029597131) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3364118388477 : Int) * 1099511627776 = (3364118388477 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogP6) / ((1 : Rat) - (q11EdgeS004G022082F02LogY ^ 2))))) + ((q11EdgeS004G022082F02LogK : Rat) * L2.lo))) = q11EdgeS004G022082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3364118388524 : Int) * 274877906944 = (841029597131 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082F02LogY * q11EdgeS004G022082F02LogP6) / ((1 : Rat) - (q11EdgeS004G022082F02LogY ^ 2))))) + ((q11EdgeS004G022082F02LogUp - q11EdgeS004G022082F02LogDown) / q11EdgeS004G022082F02LogDown)) + ((q11EdgeS004G022082F02LogK : Rat) * L2.hi))) = q11EdgeS004G022082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G022082F02LogValue : QI := ⟨((3364118388477 : Rat) / 1099511627776), ((841029597131 : Rat) / 274877906944)⟩
theorem q11EdgeS004G022082F02LogValue_exact : logI q11EdgeS004G022082F02LogArgument = q11EdgeS004G022082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G022082F02LogArgument q11EdgeS004G022082F02LogK q11EdgeS004G022082F02LogPositive q11EdgeS004G022082F02LogValue q11EdgeS004G022082F02LogK_exact q11EdgeS004G022082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F02LogArgument = N3.frac (720659336563616700200366995903856977062906361) (33801956577382884354898591649445684025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33801956577382884354898591649445684025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33801956577382884354898591649445684024999999 rfl
  have hInt7 : (0 : Int) * 33801956577382884354898591649445684025000000 < (720659336563616700200366995903856977062906361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 720659336563616700200366995903856977062906360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G022082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082F02LogPositive.lo = N3.frac (3364118388477) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G022082F02LogPositive.hi = N3.frac (841029597131) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G022082F02LogValue.lo = N3.frac (3364118388477) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G022082F02LogValue.hi = N3.frac (841029597131) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3364118388477 : Int) * 1099511627776 = (3364118388477 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G022082F02LogPositive.lo = q11EdgeS004G022082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (841029597131 : Int) * 274877906944 = (841029597131 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G022082F02LogPositive.hi = q11EdgeS004G022082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G022082F02AtanMagnitude : Rat := ((26444607984109795193269 : Rat) / 4619745136950000000000)
def q11EdgeS004G022082F02AtanReduced : Rat := ((4619745136950000000000 : Rat) / 26444607984109795193269)
def q11EdgeS004G022082F02AtanRatio : Rat := ((-7965627436309795193269 : Rat) / 110398177073389180773076)
def q11EdgeS004G022082F02AtanDown : Rat := ((-79333737395 : Rat) / 1099511627776)
def q11EdgeS004G022082F02AtanUp : Rat := ((-39666868697 : Rat) / 549755813888)
def q11EdgeS004G022082F02AtanIndex : Nat := 1
theorem q11EdgeS004G022082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G022082F02AtanArgument = q11EdgeS004G022082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G022082F02AtanArgument = N3.frac (26444607984109795193269) (4619745136950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt5 : (0 : Int) * 4619745136950000000000 ≤ (26444607984109795193269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26444607984109795193269 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G022082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G022082F02AtanMagnitude = N3.frac (26444607984109795193269) (4619745136950000000000) := rfl
  have hInt8 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (26444607984109795193269 : Int) * 4619745136950000000000 = (26444607984109795193269 : Int) * 4619745136950000000000 := rfl
  have hBridge11 : q11EdgeS004G022082F02AtanArgument = q11EdgeS004G022082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G022082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G022082F02AtanMagnitude = q11EdgeS004G022082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G022082F02AtanMagnitude = N3.frac (26444607984109795193269) (4619745136950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt5 : (1 : Int) * 4619745136950000000000 < (26444607984109795193269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21824862847159795193268 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G022082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26444607984109795193269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (26444607984109795193269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4619745136950000000000 * (26444607984109795193269 : Int) = (4619745136950000000000 : Int) * 1 * (26444607984109795193269 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G022082F02AtanMagnitude) = N3.frac (4619745136950000000000) (26444607984109795193269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G022082F02AtanReduced = N3.frac (4619745136950000000000) (26444607984109795193269) := rfl
  have hInt14 : (26444607984109795193269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (26444607984109795193269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4619745136950000000000 : Int) * 26444607984109795193269 = (4619745136950000000000 : Int) * 26444607984109795193269 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G022082F02AtanMagnitude) = q11EdgeS004G022082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G022082F02AtanIndex_exact : atIdx q11EdgeS004G022082F02AtanReduced = q11EdgeS004G022082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G022082F02AtanReduced = N3.frac (4619745136950000000000) (26444607984109795193269) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (26444607984109795193269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26444607984109795193268 rfl
  have hInt12 : (1 : Int) * 26444607984109795193269 ≤ (4619745136950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10513353111490204806731 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (26444607984109795193269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26444607984109795193268 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (4619745136950000000000 : Int) * 8 < (3 : Int) * 26444607984109795193269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42375862856729385579806 rfl
  have hBridge25 : q11EdgeS004G022082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G022082F02AtanIndex]
theorem q11EdgeS004G022082F02AtanRatio_exact : (q11EdgeS004G022082F02AtanReduced - (q11EdgeS004G022082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G022082F02AtanReduced * ((q11EdgeS004G022082F02AtanIndex : Rat) / 4)) = q11EdgeS004G022082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G022082F02AtanReduced = N3.frac (4619745136950000000000) (26444607984109795193269) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G022082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G022082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G022082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G022082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (26444607984109795193269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (105778431936439180773076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4619745136950000000000 : Int) * 4 - (1 : Int) * 26444607984109795193269) * (105778431936439180773076 : Int) = (-7965627436309795193269 : Int) * 26444607984109795193269 * 4 := rfl
  have hBridge16 : (q11EdgeS004G022082F02AtanReduced - ((q11EdgeS004G022082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-7965627436309795193269) (105778431936439180773076) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (26444607984109795193269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26444607984109795193269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4619745136950000000000 : Int) * (1 : Int) * (26444607984109795193269 : Int) = (1154936284237500000000 : Int) * 26444607984109795193269 * 4 := rfl
  have hBridge22 : (q11EdgeS004G022082F02AtanReduced * ((q11EdgeS004G022082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1154936284237500000000) (26444607984109795193269) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26444607984109795193269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26444607984109795193269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 26444607984109795193269 + (1154936284237500000000 : Int) * 1) * (26444607984109795193269 : Int) = (27599544268347295193269 : Int) * 1 * 26444607984109795193269 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G022082F02AtanReduced * ((q11EdgeS004G022082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (27599544268347295193269) (26444607984109795193269) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (105778431936439180773076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (26444607984109795193269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (110398177073389180773076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27599544268347295193269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-7965627436309795193269 : Int) * 26444607984109795193269 * (110398177073389180773076 : Int) = (-7965627436309795193269 : Int) * 105778431936439180773076 * (27599544268347295193269 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G022082F02AtanReduced - ((q11EdgeS004G022082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082F02AtanReduced * ((q11EdgeS004G022082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-7965627436309795193269) (110398177073389180773076) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G022082F02AtanRatio = N3.frac (-7965627436309795193269) (110398177073389180773076) := rfl
  have hInt35 : (110398177073389180773076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (110398177073389180773076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-7965627436309795193269 : Int) * 110398177073389180773076 = (-7965627436309795193269 : Int) * 110398177073389180773076 := rfl
  have hBridge38 : ((q11EdgeS004G022082F02AtanReduced - ((q11EdgeS004G022082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082F02AtanReduced * ((q11EdgeS004G022082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G022082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G022082F02AtanDown_exact : rdn q11EdgeS004G022082F02AtanRatio = q11EdgeS004G022082F02AtanDown := by
  have hBridge1 : q11EdgeS004G022082F02AtanRatio = N3.frac (-7965627436309795193269) (110398177073389180773076) := rfl
  have hInt2 : 0 < (110398177073389180773076 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-79333737395 : Int) * 110398177073389180773076 ≤ (-7965627436309795193269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72818230521015761737276 rfl
  have hInt4 : (-7965627436309795193269 : Int) * 1099511627776 < ((-79333737395 : Int)+1) * 110398177073389180773076 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37579946552373419035799 rfl
  have hBridge5 : (rdn q11EdgeS004G022082F02AtanRatio) = N3.frac (-79333737395) 1099511627776 := root129_rdn_cert (-79333737395 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082F02AtanDown = N3.frac (-79333737395) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-79333737395 : Int) * 1099511627776 = (-79333737395 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G022082F02AtanRatio) = q11EdgeS004G022082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G022082F02AtanUp_exact : rup q11EdgeS004G022082F02AtanRatio = q11EdgeS004G022082F02AtanUp := by
  have hBridge1 : q11EdgeS004G022082F02AtanRatio = N3.frac (-7965627436309795193269) (110398177073389180773076) := rfl
  have hInt2 : 0 < (110398177073389180773076 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-79333737394 : Int)-1) * 110398177073389180773076 < (-7965627436309795193269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72818230521015761737275 rfl
  have hInt4 : (-7965627436309795193269 : Int) * 1099511627776 ≤ (-79333737394 : Int) * 110398177073389180773076 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37579946552373419035800 rfl
  have hBridge5 : (rup q11EdgeS004G022082F02AtanRatio) = N3.frac (-79333737394) 1099511627776 := root129_rup_cert (-79333737394 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082F02AtanUp = N3.frac (-39666868697) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-79333737394 : Int) * 549755813888 = (-39666868697 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G022082F02AtanRatio) = q11EdgeS004G022082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G022082F02AtanH0 : Rat := ((162400306058113067404623546031477808162272899742174270021331134141098105038569020117180504371855920731500921305881061887163 : Rat) / (63 * 2 ^ 400))
def q11EdgeS004G022082F02AtanH1 : Rat := ((44716131469940629591914392029126231808691498723179731661014621231964458237333486662695333036053181 : Rat) / (63 * 2 ^ 320))
def q11EdgeS004G022082F02AtanH2 : Rat := ((110899103329204629299604175998003680897742459543127793943608454763855662263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS004G022082F02AtanH3 : Rat := ((13100480091508397349277273367333266135422270112109 : Rat) / (63 * 2 ^ 160))
def q11EdgeS004G022082F02AtanH4 : Rat := ((1203776312614490139026701 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G022082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082F02AtanP1 : Rat := ((6293841889058821386025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G022082F02AtanP2 : Rat := ((39612445724471513327669828357903902065300625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G022082F02AtanP3 : Rat := ((249314470228747821930263648154978462342728444286117467820798765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G022082F02AtanP4 : Rat := ((1569145856274201476377149731257899008863622124358791375818254237653300985341671625390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G022082F02AtanP5 : Rat := ((9875955920261642056189582914306662686948993100987360440093509194913553183422984760540526946086516144541015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G022082F02AtanP6 : Rat := ((62157705065441184028721682837889473208099043086504746850080242585046140951107778969605093792870006451739692148413957401523681640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G022082F02AtanH6_exact : hsum (-q11EdgeS004G022082F02AtanDown ^ 2) 6 0 = q11EdgeS004G022082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G022082F02AtanDown = N3.frac (-79333737395) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-79333737395 : Int) * (-79333737395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6293841889058821386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F02AtanDown ^ 2) = (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) := pow_two q11EdgeS004G022082F02AtanDown
  have hBridge8 : (q11EdgeS004G022082F02AtanDown ^ 2) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F02AtanDown ^ 2)) = N3.frac (-6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G022082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G022082F02AtanH5_exact : hsum (-q11EdgeS004G022082F02AtanDown ^ 2) 5 1 = q11EdgeS004G022082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G022082F02AtanDown = N3.frac (-79333737395) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-79333737395 : Int) * (-79333737395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6293841889058821386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F02AtanDown ^ 2) = (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) := pow_two q11EdgeS004G022082F02AtanDown
  have hBridge8 : (q11EdgeS004G022082F02AtanDown ^ 2) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F02AtanDown ^ 2)) = N3.frac (-6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6293841889058821386025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F02AtanDown ^ 2)) * q11EdgeS004G022082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082F02AtanDown ^ 2)) * q11EdgeS004G022082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082F02AtanDown ^ 2)) * q11EdgeS004G022082F02AtanH6)) = q11EdgeS004G022082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F02AtanDown ^ 2) 5 0 q11EdgeS004G022082F02AtanH6 q11EdgeS004G022082F02AtanH5 q11EdgeS004G022082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8a01b046cd540c50 : q11EdgeS004G022082F02AtanH4 = N3.frac (1203776312614490139026701) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G022082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F02AtanH4_exact : hsum (-q11EdgeS004G022082F02AtanDown ^ 2) 4 2 = q11EdgeS004G022082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G022082F02AtanDown = N3.frac (-79333737395) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-79333737395 : Int) * (-79333737395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6293841889058821386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F02AtanDown ^ 2) = (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) := pow_two q11EdgeS004G022082F02AtanDown
  have hBridge8 : (q11EdgeS004G022082F02AtanDown ^ 2) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F02AtanDown ^ 2)) = N3.frac (-6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F02AtanH4 = N3.frac (1203776312614490139026701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8a01b046cd540c50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-6293841889058821386025 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-572167444459892853275 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F02AtanDown ^ 2)) * q11EdgeS004G022082F02AtanH5) = N3.frac (-572167444459892853275) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-572167444459892853275 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1203776312614490139026701 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082F02AtanDown ^ 2)) * q11EdgeS004G022082F02AtanH5)) = N3.frac (1203776312614490139026701) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1203776312614490139026701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1203776312614490139026701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082F02AtanDown ^ 2)) * q11EdgeS004G022082F02AtanH5)) = q11EdgeS004G022082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F02AtanDown ^ 2) 4 1 q11EdgeS004G022082F02AtanH5 q11EdgeS004G022082F02AtanH4 q11EdgeS004G022082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_99e205fbf7f85176 : q11EdgeS004G022082F02AtanH3 = N3.frac (13100480091508397349277273367333266135422270112109) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G022082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F02AtanH3_exact : hsum (-q11EdgeS004G022082F02AtanDown ^ 2) 3 3 = q11EdgeS004G022082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G022082F02AtanDown = N3.frac (-79333737395) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-79333737395 : Int) * (-79333737395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6293841889058821386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F02AtanDown ^ 2) = (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) := pow_two q11EdgeS004G022082F02AtanDown
  have hBridge8 : (q11EdgeS004G022082F02AtanDown ^ 2) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F02AtanDown ^ 2)) = N3.frac (-6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F02AtanH3 = N3.frac (13100480091508397349277273367333266135422270112109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_99e205fbf7f85176
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F02AtanH4 = N3.frac (1203776312614490139026701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8a01b046cd540c50
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-6293841889058821386025 : Int) * (1203776312614490139026701 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-7576377781389844936555732444754434497303253525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F02AtanDown ^ 2)) * q11EdgeS004G022082F02AtanH4) = N3.frac (-7576377781389844936555732444754434497303253525) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-7576377781389844936555732444754434497303253525 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13100480091508397349277273367333266135422270112109 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082F02AtanDown ^ 2)) * q11EdgeS004G022082F02AtanH4)) = N3.frac (13100480091508397349277273367333266135422270112109) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13100480091508397349277273367333266135422270112109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13100480091508397349277273367333266135422270112109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082F02AtanDown ^ 2)) * q11EdgeS004G022082F02AtanH4)) = q11EdgeS004G022082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F02AtanDown ^ 2) 3 2 q11EdgeS004G022082F02AtanH4 q11EdgeS004G022082F02AtanH3 q11EdgeS004G022082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2c97a25743980bea : q11EdgeS004G022082F02AtanH2 = N3.frac (110899103329204629299604175998003680897742459543127793943608454763855662263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G022082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F02AtanH2_exact : hsum (-q11EdgeS004G022082F02AtanDown ^ 2) 2 4 = q11EdgeS004G022082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G022082F02AtanDown = N3.frac (-79333737395) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-79333737395 : Int) * (-79333737395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6293841889058821386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F02AtanDown ^ 2) = (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) := pow_two q11EdgeS004G022082F02AtanDown
  have hBridge8 : (q11EdgeS004G022082F02AtanDown ^ 2) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F02AtanDown ^ 2)) = N3.frac (-6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F02AtanH2 = N3.frac (110899103329204629299604175998003680897742459543127793943608454763855662263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c97a25743980bea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F02AtanH3 = N3.frac (13100480091508397349277273367333266135422270112109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_99e205fbf7f85176
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-6293841889058821386025 : Int) * (13100480091508397349277273367333266135422270112109 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-82452350366716692828713309760037119877805192007240083610547183515876725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F02AtanDown ^ 2)) * q11EdgeS004G022082F02AtanH3) = N3.frac (-82452350366716692828713309760037119877805192007240083610547183515876725) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-82452350366716692828713309760037119877805192007240083610547183515876725 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110899103329204629299604175998003680897742459543127793943608454763855662263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082F02AtanDown ^ 2)) * q11EdgeS004G022082F02AtanH3)) = N3.frac (110899103329204629299604175998003680897742459543127793943608454763855662263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110899103329204629299604175998003680897742459543127793943608454763855662263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110899103329204629299604175998003680897742459543127793943608454763855662263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082F02AtanDown ^ 2)) * q11EdgeS004G022082F02AtanH3)) = q11EdgeS004G022082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F02AtanDown ^ 2) 2 3 q11EdgeS004G022082F02AtanH3 q11EdgeS004G022082F02AtanH2 q11EdgeS004G022082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_293a51b48ec1cf49 : q11EdgeS004G022082F02AtanH1 = N3.frac (44716131469940629591914392029126231808691498723179731661014621231964458237333486662695333036053181) (((63 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G022082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F02AtanH1_exact : hsum (-q11EdgeS004G022082F02AtanDown ^ 2) 1 5 = q11EdgeS004G022082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G022082F02AtanDown = N3.frac (-79333737395) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-79333737395 : Int) * (-79333737395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6293841889058821386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F02AtanDown ^ 2) = (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) := pow_two q11EdgeS004G022082F02AtanDown
  have hBridge8 : (q11EdgeS004G022082F02AtanDown ^ 2) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F02AtanDown ^ 2)) = N3.frac (-6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F02AtanH1 = N3.frac (44716131469940629591914392029126231808691498723179731661014621231964458237333486662695333036053181) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_293a51b48ec1cf49
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F02AtanH2 = N3.frac (110899103329204629299604175998003680897742459543127793943608454763855662263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c97a25743980bea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-6293841889058821386025 : Int) * (110899103329204629299604175998003680897742459543127793943608454763855662263 : Int) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (-139596284398482138381063800434362597965296246309976507873252532302156004059964887786870789614915 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F02AtanDown ^ 2)) * q11EdgeS004G022082F02AtanH2) = N3.frac (-139596284398482138381063800434362597965296246309976507873252532302156004059964887786870789614915) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 320 : Nat) : Int) + (-139596284398482138381063800434362597965296246309976507873252532302156004059964887786870789614915 : Int) * 3) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (44716131469940629591914392029126231808691498723179731661014621231964458237333486662695333036053181 : Int) * 3 * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082F02AtanDown ^ 2)) * q11EdgeS004G022082F02AtanH2)) = N3.frac (44716131469940629591914392029126231808691498723179731661014621231964458237333486662695333036053181) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (44716131469940629591914392029126231808691498723179731661014621231964458237333486662695333036053181 : Int) * ((63 * 2 ^ 320 : Nat) : Int) = (44716131469940629591914392029126231808691498723179731661014621231964458237333486662695333036053181 : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082F02AtanDown ^ 2)) * q11EdgeS004G022082F02AtanH2)) = q11EdgeS004G022082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F02AtanDown ^ 2) 1 4 q11EdgeS004G022082F02AtanH2 q11EdgeS004G022082F02AtanH1 q11EdgeS004G022082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_950796ff6b7081b1 : q11EdgeS004G022082F02AtanH0 = N3.frac (162400306058113067404623546031477808162272899742174270021331134141098105038569020117180504371855920731500921305881061887163) (((63 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G022082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F02AtanH0_exact : hsum (-q11EdgeS004G022082F02AtanDown ^ 2) 0 6 = q11EdgeS004G022082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G022082F02AtanDown = N3.frac (-79333737395) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-79333737395 : Int) * (-79333737395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6293841889058821386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F02AtanDown ^ 2) = (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) := pow_two q11EdgeS004G022082F02AtanDown
  have hBridge8 : (q11EdgeS004G022082F02AtanDown ^ 2) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F02AtanDown ^ 2)) = N3.frac (-6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F02AtanH0 = N3.frac (162400306058113067404623546031477808162272899742174270021331134141098105038569020117180504371855920731500921305881061887163) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_950796ff6b7081b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F02AtanH1 = N3.frac (44716131469940629591914392029126231808691498723179731661014621231964458237333486662695333036053181) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_293a51b48ec1cf49
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-6293841889058821386025 : Int) * (44716131469940629591914392029126231808691498723179731661014621231964458237333486662695333036053181 : Int) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (-281436261362173743699361804711939920498565206066811287000405320962695148491975144487152884792762648960978528402030195525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F02AtanDown ^ 2)) * q11EdgeS004G022082F02AtanH1) = N3.frac (-281436261362173743699361804711939920498565206066811287000405320962695148491975144487152884792762648960978528402030195525) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 400 : Nat) : Int) + (-281436261362173743699361804711939920498565206066811287000405320962695148491975144487152884792762648960978528402030195525 : Int) * 1) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (162400306058113067404623546031477808162272899742174270021331134141098105038569020117180504371855920731500921305881061887163 : Int) * 1 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082F02AtanDown ^ 2)) * q11EdgeS004G022082F02AtanH1)) = N3.frac (162400306058113067404623546031477808162272899742174270021331134141098105038569020117180504371855920731500921305881061887163) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (162400306058113067404623546031477808162272899742174270021331134141098105038569020117180504371855920731500921305881061887163 : Int) * ((63 * 2 ^ 400 : Nat) : Int) = (162400306058113067404623546031477808162272899742174270021331134141098105038569020117180504371855920731500921305881061887163 : Int) * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082F02AtanDown ^ 2)) * q11EdgeS004G022082F02AtanH1)) = q11EdgeS004G022082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F02AtanDown ^ 2) 0 5 q11EdgeS004G022082F02AtanH1 q11EdgeS004G022082F02AtanH0 q11EdgeS004G022082F02AtanH1_exact hBridge33
theorem q11EdgeS004G022082F02AtanP0_exact : (q11EdgeS004G022082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G022082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G022082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f9e0416fab49d0da : q11EdgeS004G022082F02AtanP1 = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G022082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F02AtanP1_exact : (q11EdgeS004G022082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G022082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G022082F02AtanP1 = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f9e0416fab49d0da
  have hBridge2 : q11EdgeS004G022082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082F02AtanDown = N3.frac (-79333737395) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-79333737395 : Int) * (-79333737395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6293841889058821386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F02AtanDown ^ 2) = (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) := pow_two q11EdgeS004G022082F02AtanDown
  have hBridge10 : (q11EdgeS004G022082F02AtanDown ^ 2) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6293841889058821386025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6293841889058821386025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F02AtanP0 * (q11EdgeS004G022082F02AtanDown ^ 2)) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6293841889058821386025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6293841889058821386025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F02AtanP0 * (q11EdgeS004G022082F02AtanDown ^ 2)) = q11EdgeS004G022082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F02AtanDown ^ 2) 0 q11EdgeS004G022082F02AtanP0 q11EdgeS004G022082F02AtanP1 q11EdgeS004G022082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1959737c30d46892 : q11EdgeS004G022082F02AtanP2 = N3.frac (39612445724471513327669828357903902065300625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G022082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F02AtanP2_exact : (q11EdgeS004G022082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G022082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G022082F02AtanP2 = N3.frac (39612445724471513327669828357903902065300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1959737c30d46892
  have hBridge2 : q11EdgeS004G022082F02AtanP1 = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f9e0416fab49d0da
  have hBridge3 : q11EdgeS004G022082F02AtanDown = N3.frac (-79333737395) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-79333737395 : Int) * (-79333737395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6293841889058821386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F02AtanDown ^ 2) = (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) := pow_two q11EdgeS004G022082F02AtanDown
  have hBridge10 : (q11EdgeS004G022082F02AtanDown ^ 2) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6293841889058821386025 : Int) * (6293841889058821386025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (39612445724471513327669828357903902065300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F02AtanP1 * (q11EdgeS004G022082F02AtanDown ^ 2)) = N3.frac (39612445724471513327669828357903902065300625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39612445724471513327669828357903902065300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (39612445724471513327669828357903902065300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F02AtanP1 * (q11EdgeS004G022082F02AtanDown ^ 2)) = q11EdgeS004G022082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F02AtanDown ^ 2) 1 q11EdgeS004G022082F02AtanP1 q11EdgeS004G022082F02AtanP2 q11EdgeS004G022082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d5650f9e52aa9aab : q11EdgeS004G022082F02AtanP3 = N3.frac (249314470228747821930263648154978462342728444286117467820798765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G022082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F02AtanP3_exact : (q11EdgeS004G022082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G022082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G022082F02AtanP3 = N3.frac (249314470228747821930263648154978462342728444286117467820798765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d5650f9e52aa9aab
  have hBridge2 : q11EdgeS004G022082F02AtanP2 = N3.frac (39612445724471513327669828357903902065300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1959737c30d46892
  have hBridge3 : q11EdgeS004G022082F02AtanDown = N3.frac (-79333737395) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-79333737395 : Int) * (-79333737395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6293841889058821386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F02AtanDown ^ 2) = (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) := pow_two q11EdgeS004G022082F02AtanDown
  have hBridge10 : (q11EdgeS004G022082F02AtanDown ^ 2) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39612445724471513327669828357903902065300625 : Int) * (6293841889058821386025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (249314470228747821930263648154978462342728444286117467820798765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F02AtanP2 * (q11EdgeS004G022082F02AtanDown ^ 2)) = N3.frac (249314470228747821930263648154978462342728444286117467820798765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (249314470228747821930263648154978462342728444286117467820798765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (249314470228747821930263648154978462342728444286117467820798765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F02AtanP2 * (q11EdgeS004G022082F02AtanDown ^ 2)) = q11EdgeS004G022082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F02AtanDown ^ 2) 2 q11EdgeS004G022082F02AtanP2 q11EdgeS004G022082F02AtanP3 q11EdgeS004G022082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_08d586d9083e4024 : q11EdgeS004G022082F02AtanP4 = N3.frac (1569145856274201476377149731257899008863622124358791375818254237653300985341671625390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G022082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F02AtanP4_exact : (q11EdgeS004G022082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G022082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G022082F02AtanP4 = N3.frac (1569145856274201476377149731257899008863622124358791375818254237653300985341671625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_08d586d9083e4024
  have hBridge2 : q11EdgeS004G022082F02AtanP3 = N3.frac (249314470228747821930263648154978462342728444286117467820798765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d5650f9e52aa9aab
  have hBridge3 : q11EdgeS004G022082F02AtanDown = N3.frac (-79333737395) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-79333737395 : Int) * (-79333737395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6293841889058821386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F02AtanDown ^ 2) = (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) := pow_two q11EdgeS004G022082F02AtanDown
  have hBridge10 : (q11EdgeS004G022082F02AtanDown ^ 2) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (249314470228747821930263648154978462342728444286117467820798765625 : Int) * (6293841889058821386025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1569145856274201476377149731257899008863622124358791375818254237653300985341671625390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F02AtanP3 * (q11EdgeS004G022082F02AtanDown ^ 2)) = N3.frac (1569145856274201476377149731257899008863622124358791375818254237653300985341671625390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1569145856274201476377149731257899008863622124358791375818254237653300985341671625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1569145856274201476377149731257899008863622124358791375818254237653300985341671625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F02AtanP3 * (q11EdgeS004G022082F02AtanDown ^ 2)) = q11EdgeS004G022082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F02AtanDown ^ 2) 3 q11EdgeS004G022082F02AtanP3 q11EdgeS004G022082F02AtanP4 q11EdgeS004G022082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b724192e509299bc : q11EdgeS004G022082F02AtanP5 = N3.frac (9875955920261642056189582914306662686948993100987360440093509194913553183422984760540526946086516144541015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G022082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F02AtanP5_exact : (q11EdgeS004G022082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G022082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G022082F02AtanP5 = N3.frac (9875955920261642056189582914306662686948993100987360440093509194913553183422984760540526946086516144541015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b724192e509299bc
  have hBridge2 : q11EdgeS004G022082F02AtanP4 = N3.frac (1569145856274201476377149731257899008863622124358791375818254237653300985341671625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_08d586d9083e4024
  have hBridge3 : q11EdgeS004G022082F02AtanDown = N3.frac (-79333737395) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-79333737395 : Int) * (-79333737395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6293841889058821386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F02AtanDown ^ 2) = (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) := pow_two q11EdgeS004G022082F02AtanDown
  have hBridge10 : (q11EdgeS004G022082F02AtanDown ^ 2) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1569145856274201476377149731257899008863622124358791375818254237653300985341671625390625 : Int) * (6293841889058821386025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (9875955920261642056189582914306662686948993100987360440093509194913553183422984760540526946086516144541015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F02AtanP4 * (q11EdgeS004G022082F02AtanDown ^ 2)) = N3.frac (9875955920261642056189582914306662686948993100987360440093509194913553183422984760540526946086516144541015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9875955920261642056189582914306662686948993100987360440093509194913553183422984760540526946086516144541015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (9875955920261642056189582914306662686948993100987360440093509194913553183422984760540526946086516144541015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F02AtanP4 * (q11EdgeS004G022082F02AtanDown ^ 2)) = q11EdgeS004G022082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F02AtanDown ^ 2) 4 q11EdgeS004G022082F02AtanP4 q11EdgeS004G022082F02AtanP5 q11EdgeS004G022082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5ab725117f1e1a5b : q11EdgeS004G022082F02AtanP6 = N3.frac (62157705065441184028721682837889473208099043086504746850080242585046140951107778969605093792870006451739692148413957401523681640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G022082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F02AtanP6_exact : (q11EdgeS004G022082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G022082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G022082F02AtanP6 = N3.frac (62157705065441184028721682837889473208099043086504746850080242585046140951107778969605093792870006451739692148413957401523681640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5ab725117f1e1a5b
  have hBridge2 : q11EdgeS004G022082F02AtanP5 = N3.frac (9875955920261642056189582914306662686948993100987360440093509194913553183422984760540526946086516144541015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b724192e509299bc
  have hBridge3 : q11EdgeS004G022082F02AtanDown = N3.frac (-79333737395) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-79333737395 : Int) * (-79333737395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6293841889058821386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F02AtanDown ^ 2) = (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanDown) := pow_two q11EdgeS004G022082F02AtanDown
  have hBridge10 : (q11EdgeS004G022082F02AtanDown ^ 2) = N3.frac (6293841889058821386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9875955920261642056189582914306662686948993100987360440093509194913553183422984760540526946086516144541015625 : Int) * (6293841889058821386025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (62157705065441184028721682837889473208099043086504746850080242585046140951107778969605093792870006451739692148413957401523681640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F02AtanP5 * (q11EdgeS004G022082F02AtanDown ^ 2)) = N3.frac (62157705065441184028721682837889473208099043086504746850080242585046140951107778969605093792870006451739692148413957401523681640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62157705065441184028721682837889473208099043086504746850080242585046140951107778969605093792870006451739692148413957401523681640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (62157705065441184028721682837889473208099043086504746850080242585046140951107778969605093792870006451739692148413957401523681640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F02AtanP5 * (q11EdgeS004G022082F02AtanDown ^ 2)) = q11EdgeS004G022082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F02AtanDown ^ 2) 5 q11EdgeS004G022082F02AtanP5 q11EdgeS004G022082F02AtanP6 q11EdgeS004G022082F02AtanP5_exact hBridge19
def q11EdgeS004G022082F02AtanSeries : QI := ⟨((-202482625313137014846994365501523549248429613965692848470437746884942428976630650756659158838567657599936451275812667865172836608840250536792150214168871019005 : Rat) / (819 * 2 ^ 520)), ((-202482625310579681452701174929926893505489411507454982288168542192099046249053081389306748954840166240898526296837252610252201732239835749972962091762296708611 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS004G022082F02AtanShifted : QI := ⟨((231831255488584691161544932090687454386749746011667965880907399298813151914051623924446000560055501501614166162651947059239105019970982055807660114255472368885428183331406559 : Rat) / (390529632568359375 * 2 ^ 520)), ((231831255489804122752538555755182743759914103775285256009239953259451555738796628073132109030462115645808912811763287837326263488041030201841705825094907107844024474477886753 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS004G022082F02AtanPositive : QI := ⟨((1873748106188422870881367683141671661415488879309435340162376621892604549187085340345832068033164007216616253188041538927240028826480069380622273445688269632472786410262659807 : Rat) / (390529632568359375 * 2 ^ 520)), ((1873748106189642302479063574075834301267505242977307139554872750442516128168297383570695010451709192511934495351190168467093627780301296772047691489305404713708072861648387361 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS004G022082F02AtanValue : QI := ⟨((1536948429079 : Rat) / 1099511627776), ((1536948429081 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_36c9c6341547f28e : q11EdgeS004G022082F02AtanSeries.lo = N3.frac (-202482625313137014846994365501523549248429613965692848470437746884942428976630650756659158838567657599936451275812667865172836608840250536792150214168871019005) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G022082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b28cb389b5bb227d : q11EdgeS004G022082F02AtanSeries.hi = N3.frac (-202482625310579681452701174929926893505489411507454982288168542192099046249053081389306748954840166240898526296837252610252201732239835749972962091762296708611) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G022082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F02AtanSeries_exact : atser q11EdgeS004G022082F02AtanRatio = q11EdgeS004G022082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G022082F02AtanRatio q11EdgeS004G022082F02AtanDown q11EdgeS004G022082F02AtanUp q11EdgeS004G022082F02AtanH0 q11EdgeS004G022082F02AtanP6 q11EdgeS004G022082F02AtanSeries
    q11EdgeS004G022082F02AtanDown_exact q11EdgeS004G022082F02AtanUp_exact q11EdgeS004G022082F02AtanH0_exact q11EdgeS004G022082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F02AtanDown = N3.frac (-79333737395) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G022082F02AtanUp = N3.frac (-39666868697) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G022082F02AtanH0 = N3.frac (162400306058113067404623546031477808162272899742174270021331134141098105038569020117180504371855920731500921305881061887163) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_950796ff6b7081b1
  have hBridge7 : q11EdgeS004G022082F02AtanP6 = N3.frac (62157705065441184028721682837889473208099043086504746850080242585046140951107778969605093792870006451739692148413957401523681640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5ab725117f1e1a5b
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-79333737395 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79333737394 rfl
  have hBridge11 : q11EdgeS004G022082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (-79333737395 : Int) * (162400306058113067404623546031477808162272899742174270021331134141098105038569020117180504371855920731500921305881061887163 : Int) * (((63 * 2 ^ 440 : Nat) : Int) : Int) = (-12883823233681969698696338609694954836515945774470816744198105244287395942061960988558870261650467044088830395081328632859932563560385 : Int) * 1099511627776 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanH0) = N3.frac (-12883823233681969698696338609694954836515945774470816744198105244287395942061960988558870261650467044088830395081328632859932563560385) (((63 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G022082F02AtanDown) = N3.frac (79333737395) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-79333737395) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (79333737395 : Int) * (62157705065441184028721682837889473208099043086504746850080242585046140951107778969605093792870006451739692148413957401523681640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4931203050737572183552474123803601823526217671375557855025219399919946500173340071116354197817893615214272477800416262245196332150926513671875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G022082F02AtanDown) * q11EdgeS004G022082F02AtanP6) = N3.frac (4931203050737572183552474123803601823526217671375557855025219399919946500173340071116354197817893615214272477800416262245196332150926513671875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4931203050737572183552474123803601823526217671375557855025219399919946500173340071116354197817893615214272477800416262245196332150926513671875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4931203050737572183552474123803601823526217671375557855025219399919946500173340071116354197817893615214272477800416262245196332150926513671875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G022082F02AtanDown) * q11EdgeS004G022082F02AtanP6) / (13 : Rat)) = N3.frac (4931203050737572183552474123803601823526217671375557855025219399919946500173340071116354197817893615214272477800416262245196332150926513671875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt33 : ((-12883823233681969698696338609694954836515945774470816744198105244287395942061960988558870261650467044088830395081328632859932563560385 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4931203050737572183552474123803601823526217671375557855025219399919946500173340071116354197817893615214272477800416262245196332150926513671875 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (-202482625313137014846994365501523549248429613965692848470437746884942428976630650756659158838567657599936451275812667865172836608840250536792150214168871019005 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanH0) - (((-q11EdgeS004G022082F02AtanDown) * q11EdgeS004G022082F02AtanP6) / (13 : Rat))) = N3.frac (-202482625313137014846994365501523549248429613965692848470437746884942428976630650756659158838567657599936451275812667865172836608840250536792150214168871019005) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt38 : ((-12883823233681969698696338609694954836515945774470816744198105244287395942061960988558870261650467044088830395081328632859932563560385 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4931203050737572183552474123803601823526217671375557855025219399919946500173340071116354197817893615214272477800416262245196332150926513671875 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (-202482625313136393515409972567428421636690014711863084167011153564652695798986260843400136997718696939307526221217150866840633756391207642054299197428148362755 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanH0) + (((-q11EdgeS004G022082F02AtanDown) * q11EdgeS004G022082F02AtanP6) / (13 : Rat))) = N3.frac (-202482625313136393515409972567428421636690014711863084167011153564652695798986260843400136997718696939307526221217150866840633756391207642054299197428148362755) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-39666868697 : Int) * 1099511627776 - (-79333737395 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G022082F02AtanUp - q11EdgeS004G022082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt48 : ((-202482625313136393515409972567428421636690014711863084167011153564652695798986260843400136997718696939307526221217150866840633756391207642054299197428148362755 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 520 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (-202482625310579681452701174929926893505489411507454982288168542192099046249053081389306748954840166240898526296837252610252201732239835749972962091762296708611 : Int) * ((819 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanH0) + (((-q11EdgeS004G022082F02AtanDown) * q11EdgeS004G022082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G022082F02AtanUp - q11EdgeS004G022082F02AtanDown)) = N3.frac (-202482625310579681452701174929926893505489411507454982288168542192099046249053081389306748954840166240898526296837252610252201732239835749972962091762296708611) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G022082F02AtanSeries.lo = N3.frac (-202482625313137014846994365501523549248429613965692848470437746884942428976630650756659158838567657599936451275812667865172836608840250536792150214168871019005) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36c9c6341547f28e
  have hBridge53 : q11EdgeS004G022082F02AtanSeries.hi = N3.frac (-202482625310579681452701174929926893505489411507454982288168542192099046249053081389306748954840166240898526296837252610252201732239835749972962091762296708611) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b28cb389b5bb227d
  have hInt54 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt56 : (-202482625313137014846994365501523549248429613965692848470437746884942428976630650756659158838567657599936451275812667865172836608840250536792150214168871019005 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (-202482625313137014846994365501523549248429613965692848470437746884942428976630650756659158838567657599936451275812667865172836608840250536792150214168871019005 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanH0) - (((-q11EdgeS004G022082F02AtanDown) * q11EdgeS004G022082F02AtanP6) / (13 : Rat))) = q11EdgeS004G022082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt60 : (-202482625310579681452701174929926893505489411507454982288168542192099046249053081389306748954840166240898526296837252610252201732239835749972962091762296708611 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (-202482625310579681452701174929926893505489411507454982288168542192099046249053081389306748954840166240898526296837252610252201732239835749972962091762296708611 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G022082F02AtanDown * q11EdgeS004G022082F02AtanH0) + (((-q11EdgeS004G022082F02AtanDown) * q11EdgeS004G022082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G022082F02AtanUp - q11EdgeS004G022082F02AtanDown)) = q11EdgeS004G022082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_34a1388a47a49b30 : q11EdgeS004G022082F02AtanShifted.lo = N3.frac (231831255488584691161544932090687454386749746011667965880907399298813151914051623924446000560055501501614166162651947059239105019970982055807660114255472368885428183331406559) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G022082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7139e5aec729dd52 : q11EdgeS004G022082F02AtanShifted.hi = N3.frac (231831255489804122752538555755182743759914103775285256009239953259451555738796628073132109030462115645808912811763287837326263488041030201841705825094907107844024474477886753) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G022082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F02AtanShifted_exact : atanS q11EdgeS004G022082F02AtanReduced = q11EdgeS004G022082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G022082F02AtanReduced q11EdgeS004G022082F02AtanRatio q11EdgeS004G022082F02AtanIndex q11EdgeS004G022082F02AtanSeries q11EdgeS004G022082F02AtanShifted
    q11EdgeS004G022082F02AtanIndex_exact q11EdgeS004G022082F02AtanRatio_exact q11EdgeS004G022082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G022082F02AtanSeries.lo = N3.frac (-202482625313137014846994365501523549248429613965692848470437746884942428976630650756659158838567657599936451275812667865172836608840250536792150214168871019005) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36c9c6341547f28e
  have hBridge9 : q11EdgeS004G022082F02AtanSeries.hi = N3.frac (-202482625310579681452701174929926893505489411507454982288168542192099046249053081389306748954840166240898526296837252610252201732239835749972962091762296708611) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b28cb389b5bb227d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (-202482625313137014846994365501523549248429613965692848470437746884942428976630650756659158838567657599936451275812667865172836608840250536792150214168871019005 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (231831255488584691161544932090687454386749746011667965880907399298813151914051623924446000560055501501614166162651947059239105019970982055807660114255472368885428183331406559 : Int) * 1000000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G022082F02AtanSeries.lo) = N3.frac (231831255488584691161544932090687454386749746011667965880907399298813151914051623924446000560055501501614166162651947059239105019970982055807660114255472368885428183331406559) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (-202482625310579681452701174929926893505489411507454982288168542192099046249053081389306748954840166240898526296837252610252201732239835749972962091762296708611 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (231831255489804122752538555755182743759914103775285256009239953259451555738796628073132109030462115645808912811763287837326263488041030201841705825094907107844024474477886753 : Int) * 1000000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G022082F02AtanSeries.hi) = N3.frac (231831255489804122752538555755182743759914103775285256009239953259451555738796628073132109030462115645808912811763287837326263488041030201841705825094907107844024474477886753) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G022082F02AtanShifted.lo = N3.frac (231831255488584691161544932090687454386749746011667965880907399298813151914051623924446000560055501501614166162651947059239105019970982055807660114255472368885428183331406559) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34a1388a47a49b30
  have hBridge21 : q11EdgeS004G022082F02AtanShifted.hi = N3.frac (231831255489804122752538555755182743759914103775285256009239953259451555738796628073132109030462115645808912811763287837326263488041030201841705825094907107844024474477886753) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7139e5aec729dd52
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (231831255488584691161544932090687454386749746011667965880907399298813151914051623924446000560055501501614166162651947059239105019970982055807660114255472368885428183331406559 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (231831255488584691161544932090687454386749746011667965880907399298813151914051623924446000560055501501614166162651947059239105019970982055807660114255472368885428183331406559 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G022082F02AtanSeries.lo) = q11EdgeS004G022082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (231831255489804122752538555755182743759914103775285256009239953259451555738796628073132109030462115645808912811763287837326263488041030201841705825094907107844024474477886753 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (231831255489804122752538555755182743759914103775285256009239953259451555738796628073132109030462115645808912811763287837326263488041030201841705825094907107844024474477886753 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G022082F02AtanSeries.hi) = q11EdgeS004G022082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G022082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e2bb0762cb444c9c : q11EdgeS004G022082F02AtanPositive.lo = N3.frac (1873748106188422870881367683141671661415488879309435340162376621892604549187085340345832068033164007216616253188041538927240028826480069380622273445688269632472786410262659807) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G022082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6250fd28093c96ab : q11EdgeS004G022082F02AtanPositive.hi = N3.frac (1873748106189642302479063574075834301267505242977307139554872750442516128168297383570695010451709192511934495351190168467093627780301296772047691489305404713708072861648387361) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G022082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F02AtanPositive_exact : atanP q11EdgeS004G022082F02AtanMagnitude = q11EdgeS004G022082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G022082F02AtanMagnitude q11EdgeS004G022082F02AtanReduced q11EdgeS004G022082F02AtanShifted q11EdgeS004G022082F02AtanPositive
    q11EdgeS004G022082F02AtanReduced_exact q11EdgeS004G022082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F02AtanMagnitude = N3.frac (26444607984109795193269) (4619745136950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt7 : (1 : Int) * 4619745136950000000000 < (26444607984109795193269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21824862847159795193268 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G022082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G022082F02AtanShifted.lo = N3.frac (231831255488584691161544932090687454386749746011667965880907399298813151914051623924446000560055501501614166162651947059239105019970982055807660114255472368885428183331406559) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34a1388a47a49b30
  have hBridge24 : q11EdgeS004G022082F02AtanShifted.hi = N3.frac (231831255489804122752538555755182743759914103775285256009239953259451555738796628073132109030462115645808912811763287837326263488041030201841705825094907107844024474477886753) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7139e5aec729dd52
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (231831255489804122752538555755182743759914103775285256009239953259451555738796628073132109030462115645808912811763287837326263488041030201841705825094907107844024474477886753 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1873748106188422870881367683141671661415488879309435340162376621892604549187085340345832068033164007216616253188041538927240028826480069380622273445688269632472786410262659807 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082F02AtanShifted.hi) = N3.frac (1873748106188422870881367683141671661415488879309435340162376621892604549187085340345832068033164007216616253188041538927240028826480069380622273445688269632472786410262659807) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (231831255488584691161544932090687454386749746011667965880907399298813151914051623924446000560055501501614166162651947059239105019970982055807660114255472368885428183331406559 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1873748106189642302479063574075834301267505242977307139554872750442516128168297383570695010451709192511934495351190168467093627780301296772047691489305404713708072861648387361 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082F02AtanShifted.lo) = N3.frac (1873748106189642302479063574075834301267505242977307139554872750442516128168297383570695010451709192511934495351190168467093627780301296772047691489305404713708072861648387361) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G022082F02AtanPositive.lo = N3.frac (1873748106188422870881367683141671661415488879309435340162376621892604549187085340345832068033164007216616253188041538927240028826480069380622273445688269632472786410262659807) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2bb0762cb444c9c
  have hBridge46 : q11EdgeS004G022082F02AtanPositive.hi = N3.frac (1873748106189642302479063574075834301267505242977307139554872750442516128168297383570695010451709192511934495351190168467093627780301296772047691489305404713708072861648387361) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6250fd28093c96ab
  have hInt47 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (1873748106188422870881367683141671661415488879309435340162376621892604549187085340345832068033164007216616253188041538927240028826480069380622273445688269632472786410262659807 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1873748106188422870881367683141671661415488879309435340162376621892604549187085340345832068033164007216616253188041538927240028826480069380622273445688269632472786410262659807 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082F02AtanShifted.hi) = q11EdgeS004G022082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1873748106189642302479063574075834301267505242977307139554872750442516128168297383570695010451709192511934495351190168467093627780301296772047691489305404713708072861648387361 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1873748106189642302479063574075834301267505242977307139554872750442516128168297383570695010451709192511934495351190168467093627780301296772047691489305404713708072861648387361 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082F02AtanShifted.lo) = q11EdgeS004G022082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G022082F02AtanValue_exact : atanI q11EdgeS004G022082F02AtanArgument = q11EdgeS004G022082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G022082F02AtanArgument q11EdgeS004G022082F02AtanMagnitude q11EdgeS004G022082F02AtanPositive q11EdgeS004G022082F02AtanValue
    q11EdgeS004G022082F02AtanMagnitude_exact q11EdgeS004G022082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F02AtanArgument = N3.frac (26444607984109795193269) (4619745136950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt7 : (0 : Int) * 4619745136950000000000 ≤ (26444607984109795193269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26444607984109795193269 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G022082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082F02AtanPositive.lo = N3.frac (1873748106188422870881367683141671661415488879309435340162376621892604549187085340345832068033164007216616253188041538927240028826480069380622273445688269632472786410262659807) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2bb0762cb444c9c
  have hBridge10 : q11EdgeS004G022082F02AtanPositive.hi = N3.frac (1873748106189642302479063574075834301267505242977307139554872750442516128168297383570695010451709192511934495351190168467093627780301296772047691489305404713708072861648387361) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6250fd28093c96ab
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1536948429079 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (1873748106188422870881367683141671661415488879309435340162376621892604549187085340345832068033164007216616253188041538927240028826480069380622273445688269632472786410262659807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 863572655457875905861022829022870773013417432069840535407235772272002735287756654901621241270391242157576988190081441534231820237501560204886321609346365970268836105899999232 rfl
  have hInt13 : (1873748106188422870881367683141671661415488879309435340162376621892604549187085340345832068033164007216616253188041538927240028826480069380622273445688269632472786410262659807 : Int) * 1099511627776 < ((1536948429079 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 476880798475594189909378351828031079819297485784794495886172042963364054339957575323077861537066510195711108960154407544042646318038508250451710438503106029731163894100000767 rfl
  have hBridge14 : (rdn q11EdgeS004G022082F02AtanPositive.lo) = N3.frac (1536948429079) 1099511627776 := root129_rdn_cert (1536948429079 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1536948429081 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1873748106189642302479063574075834301267505242977307139554872750442516128168297383570695010451709192511934495351190168467093627780301296772047691489305404713708072861648387361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 863898422468503222138347039387728692430810497944751725805254623539477313243968637792497112325833202554793917827874042903825738130361189788305849656180692983028829858494939135 rfl
  have hInt17 : (1873748106189642302479063574075834301267505242977307139554872750442516128168297383570695010451709192511934495351190168467093627780301296772047691489305404713708072861648387361 : Int) * 1099511627776 ≤ (1536948429081 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 476555031464966873632054141463173160401904419909883305488153191695889476383745592432201990481624549798494179322361806174448728425178878667032182391668779016971170141505060864 rfl
  have hBridge18 : (rup q11EdgeS004G022082F02AtanPositive.hi) = N3.frac (1536948429081) 1099511627776 := root129_rup_cert (1536948429081 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G022082F02AtanValue.lo = N3.frac (1536948429079) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G022082F02AtanValue.hi = N3.frac (1536948429081) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1536948429079 : Int) * 1099511627776 = (1536948429079 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G022082F02AtanPositive.lo) = q11EdgeS004G022082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1536948429081 : Int) * 1099511627776 = (1536948429081 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G022082F02AtanPositive.hi) = q11EdgeS004G022082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G022082F02 : EV := ⟨⟨((3870960599061 : Rat) / 1099511627776), ((1935480299585 : Rat) / 549755813888)⟩, ⟨((3364118388477 : Rat) / 2199023255552), ((841029597131 : Rat) / 549755813888)⟩, ⟨((1536948429079 : Rat) / 1099511627776), ((1536948429081 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G022082F02AtU_exact : edge q11EdgeS004G022082F02U q11EdgeS004G022082Y = q11EdgeS004G022082F02 := by
  refine q11Edge082_exact q11EdgeS004G022082F02U q11EdgeS004G022082Y q11EdgeS004G022082F02LogArgument q11EdgeS004G022082F02AtanArgument q11EdgeS004G022082F02LogValue q11EdgeS004G022082F02AtanValue q11EdgeS004G022082F02
    q11EdgeS004G022082F02LogArgument_exact q11EdgeS004G022082F02AtanArgument_exact q11EdgeS004G022082F02LogValue_exact q11EdgeS004G022082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F02U = N3.frac (26444607984109795193269) (5813945009834792405000) := rfl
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
  have hInt18 : (0 : Int) * 5813945009834792405000 ≤ (26444607984109795193269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26444607984109795193269 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G022082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1162789001966958481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1162789001966958480 rfl
  have hInt22 : (0 : Int) * 1162789001966958481 ≤ (923949027390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 923949027390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G022082F02LogValue.lo = N3.frac (3364118388477) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G022082F02LogValue.hi = N3.frac (841029597131) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3364118388477 : Int) * (2199023255552 : Int) = (3364118388477 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F02LogValue.lo) = N3.frac (3364118388477) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (841029597131 : Int) * (549755813888 : Int) = (841029597131 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F02LogValue.hi) = N3.frac (841029597131) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G022082F02AtanValue.lo = N3.frac (1536948429079) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G022082F02AtanValue.hi = N3.frac (1536948429081) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3364118388477 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1165095132925 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F02LogValue.lo) - (1 : Rat)) = N3.frac (1165095132925) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (511400011325088394084847347302400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (26444607984109795193269 : Int) * (1165095132925 : Int) * (511400011325088394084847347302400 : Int) = (1232419362175836724739850864811273 : Int) * 5813945009834792405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F02LogValue.lo) - (1 : Rat))) = N3.frac (1232419362175836724739850864811273) (511400011325088394084847347302400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (923949027390000000 : Int) * (1536948429079 : Int) * (9988281471193132696969674752 : Int) = (11094234423407269089639140625 : Int) * 1162789001966958481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G022082Y * q11EdgeS004G022082F02AtanValue.lo) = N3.frac (11094234423407269089639140625) (9988281471193132696969674752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (511400011325088394084847347302400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (511400011325088394084847347302400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1232419362175836724739850864811273 : Int) * 9988281471193132696969674752 + (11094234423407269089639140625 : Int) * 511400011325088394084847347302400) * (511400011325088394084847347302400 : Int) = (1800444164654288902129374864811273 : Int) * 511400011325088394084847347302400 * 9988281471193132696969674752 := rfl
  have hBridge57 : ((q11EdgeS004G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F02AtanValue.lo)) = N3.frac (1800444164654288902129374864811273) (511400011325088394084847347302400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((841029597131 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (291273783243 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F02LogValue.hi) - (1 : Rat)) = N3.frac (291273783243) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3196250070781802463030295920640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (26444607984109795193269 : Int) * (291273783243 : Int) * (3196250070781802463030295920640000 : Int) = (7702621013909703673437357998591367 : Int) * 5813945009834792405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F02LogValue.hi) - (1 : Rat))) = N3.frac (7702621013909703673437357998591367) (3196250070781802463030295920640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (923949027390000000 : Int) * (1536948429081 : Int) * (9988281471193132696969674752 : Int) = (11094234423421705793192109375 : Int) * 1162789001966958481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G022082Y * q11EdgeS004G022082F02AtanValue.hi) = N3.frac (11094234423421705793192109375) (9988281471193132696969674752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3196250070781802463030295920640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3196250070781802463030295920640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7702621013909703673437357998591367 : Int) * 9988281471193132696969674752 + (11094234423421705793192109375 : Int) * 3196250070781802463030295920640000) * (3196250070781802463030295920640000 : Int) = (11252776029404649527258832998591367 : Int) * 3196250070781802463030295920640000 * 9988281471193132696969674752 := rfl
  have hBridge77 : ((q11EdgeS004G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F02AtanValue.hi)) = N3.frac (11252776029404649527258832998591367) (3196250070781802463030295920640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (511400011325088394084847347302400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3870960599061 : Int) * 511400011325088394084847347302400 ≤ (1800444164654288902129374864811273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71400694581773777507692941672448 rfl
  have hInt80 : (1800444164654288902129374864811273 : Int) * 1099511627776 < ((3870960599061 : Int)+1) * 511400011325088394084847347302400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 439999316743314616577154405629951 rfl
  have hBridge81 : (rdn ((q11EdgeS004G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F02AtanValue.lo))) = N3.frac (3870960599061) 1099511627776 := root129_rdn_cert (3870960599061 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3196250070781802463030295920640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3870960599170 : Int)-1) * 3196250070781802463030295920640000 < (11252776029404649527258832998591367 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1975519345594085195346171282849791 rfl
  have hInt84 : (11252776029404649527258832998591367 : Int) * 1099511627776 ≤ (3870960599170 : Int) * 3196250070781802463030295920640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1220730725187717267684124637790208 rfl
  have hBridge85 : (rup ((q11EdgeS004G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F02AtanValue.hi))) = N3.frac (3870960599170) 1099511627776 := root129_rup_cert (3870960599170 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G022082F02.g.lo = N3.frac (3870960599061) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3870960599061 : Int) * 1099511627776 = (3870960599061 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F02AtanValue.lo))) = q11EdgeS004G022082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G022082F02.g.hi = N3.frac (1935480299585) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3870960599170 : Int) * 549755813888 = (1935480299585 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F02AtanValue.hi))) = q11EdgeS004G022082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G022082F02.l.lo = N3.frac (3364118388477) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3364118388477 : Int) * 2199023255552 = (3364118388477 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F02LogValue.lo) = q11EdgeS004G022082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G022082F02.l.hi = N3.frac (841029597131) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (841029597131 : Int) * 549755813888 = (841029597131 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F02LogValue.hi) = q11EdgeS004G022082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G022082F02.a.lo = N3.frac (1536948429079) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1536948429079 : Int) * 1099511627776 = (1536948429079 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G022082F02AtanValue.lo = q11EdgeS004G022082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G022082F02.a.hi = N3.frac (1536948429081) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1536948429081 : Int) * 1099511627776 = (1536948429081 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G022082F02AtanValue.hi = q11EdgeS004G022082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G022082F02_exact : edge (q11EdgeS004G022082X + frequencyEdge 2) q11EdgeS004G022082Y = q11EdgeS004G022082F02 := by
  rw [q11EdgeS004G022082F02U_exact]
  exact q11EdgeS004G022082F02AtU_exact

end Li2Lean.P0.Q11Data
end
