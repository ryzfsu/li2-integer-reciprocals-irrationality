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
def q11EdgeS004G022082F01U : Rat := ((20630662974275002788269 : Rat) / 5813945009834792405000)
def q11EdgeS004G022082F01LogArgument : Rat := ((446966299888494678614754166237567724444016361 : Rat) / 33801956577382884354898591649445684025000000)
def q11EdgeS004G022082F01AtanArgument : Rat := ((20630662974275002788269 : Rat) / 4619745136950000000000)
theorem q11EdgeS004G022082F01U_exact : q11EdgeS004G022082X + frequencyEdge 1 = q11EdgeS004G022082F01U := by
  have hBridge1 : q11EdgeS004G022082X = N3.frac (11909745459522814180769) (5813945009834792405000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11909745459522814180769 : Int) * 2 + (3 : Int) * 5813945009834792405000) * (5813945009834792405000 : Int) = (20630662974275002788269 : Int) * 5813945009834792405000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G022082X + frequencyEdge 1) = N3.frac (20630662974275002788269) (5813945009834792405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G022082F01U = N3.frac (20630662974275002788269) (5813945009834792405000) := rfl
  have hInt9 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20630662974275002788269 : Int) * 5813945009834792405000 = (20630662974275002788269 : Int) * 5813945009834792405000 := rfl
  have hBridge12 : (q11EdgeS004G022082X + frequencyEdge 1) = q11EdgeS004G022082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G022082F01LogArgument_exact : q11EdgeS004G022082F01U ^ 2 + q11EdgeS004G022082Y ^ 2 = q11EdgeS004G022082F01LogArgument := by
  have hBridge1 : q11EdgeS004G022082F01U = N3.frac (20630662974275002788269) (5813945009834792405000) := rfl
  have hInt2 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20630662974275002788269 : Int) * (20630662974275002788269 : Int) * (33801956577382884354898591649445684025000000 : Int) = (425624254758121504359451666237567724444016361 : Int) * 5813945009834792405000 * 5813945009834792405000 := rfl
  have hBridge6 : (q11EdgeS004G022082F01U * q11EdgeS004G022082F01U) = N3.frac (425624254758121504359451666237567724444016361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F01U ^ 2) = (q11EdgeS004G022082F01U * q11EdgeS004G022082F01U) := pow_two q11EdgeS004G022082F01U
  have hBridge8 : (q11EdgeS004G022082F01U ^ 2) = N3.frac (425624254758121504359451666237567724444016361) (33801956577382884354898591649445684025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((425624254758121504359451666237567724444016361 : Int) * 1352078263095315374195943665977827361 + (853681805214926970212100000000000000 : Int) * 33801956577382884354898591649445684025000000) * (33801956577382884354898591649445684025000000 : Int) = (446966299888494678614754166237567724444016361 : Int) * 33801956577382884354898591649445684025000000 * 1352078263095315374195943665977827361 := rfl
  have hBridge21 : ((q11EdgeS004G022082F01U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = N3.frac (446966299888494678614754166237567724444016361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G022082F01LogArgument = N3.frac (446966299888494678614754166237567724444016361) (33801956577382884354898591649445684025000000) := rfl
  have hInt23 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (446966299888494678614754166237567724444016361 : Int) * 33801956577382884354898591649445684025000000 = (446966299888494678614754166237567724444016361 : Int) * 33801956577382884354898591649445684025000000 := rfl
  have hBridge26 : ((q11EdgeS004G022082F01U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = q11EdgeS004G022082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G022082F01AtanArgument_exact : q11EdgeS004G022082F01U / q11EdgeS004G022082Y = q11EdgeS004G022082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G022082F01U = N3.frac (20630662974275002788269) (5813945009834792405000) := rfl
  have hBridge2 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923949027390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20630662974275002788269 : Int) * 1162789001966958481 * (4619745136950000000000 : Int) = (20630662974275002788269 : Int) * 5813945009834792405000 * (923949027390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G022082F01U / q11EdgeS004G022082Y) = N3.frac (20630662974275002788269) (4619745136950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G022082F01AtanArgument = N3.frac (20630662974275002788269) (4619745136950000000000) := rfl
  have hInt10 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20630662974275002788269 : Int) * 4619745136950000000000 = (20630662974275002788269 : Int) * 4619745136950000000000 := rfl
  have hBridge13 : (q11EdgeS004G022082F01U / q11EdgeS004G022082Y) = q11EdgeS004G022082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G022082F01LogK : Int := 4
def q11EdgeS004G022082F01LogDown : Rat := ((454341898473 : Rat) / 549755813888)
def q11EdgeS004G022082F01LogUp : Rat := ((908683796947 : Rat) / 1099511627776)
def q11EdgeS004G022082F01LogY : Rat := ((-95413915415 : Rat) / 1004097712361)
theorem q11EdgeS004G022082F01LogK_exact : logRed q11EdgeS004G022082F01LogArgument = q11EdgeS004G022082F01LogK := by
  have hBridge1 : q11EdgeS004G022082F01LogArgument = N3.frac (446966299888494678614754166237567724444016361) (33801956577382884354898591649445684025000000) := rfl
  have hInt2 : (33801956577382884354898591649445684025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4082050974444250520931028065233160830262759 : Int) * 446966299888494678614754166237567724444016361 + (53977325715647544015879800523074059516362277 : Int) * 33801956577382884354898591649445684025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G022082F01LogArgument.num = (446966299888494678614754166237567724444016361 : Int) ∧ q11EdgeS004G022082F01LogArgument.den = (33801956577382884354898591649445684025000000 : Nat) := N3.canonical hInt2 (-4082050974444250520931028065233160830262759) (53977325715647544015879800523074059516362277) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 446966299888494678614754166237567724444016361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (446966299888494678614754166237567724444016361 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 446966299888494678614754166237567724444016361 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 33801956577382884354898591649445684025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (33801956577382884354898591649445684025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 33801956577382884354898591649445684025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (540831305238126149678377466391130944400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (446966299888494678614754166237567724444016361 : Int) * 1 * (540831305238126149678377466391130944400000000 : Int) = (446966299888494678614754166237567724444016361 : Int) * 33801956577382884354898591649445684025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G022082F01LogArgument / pow2z (4 : Int)) = N3.frac (446966299888494678614754166237567724444016361) (540831305238126149678377466391130944400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (540831305238126149678377466391130944400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 540831305238126149678377466391130944399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (446966299888494678614754166237567724444016361 : Int) * 3 ≤ (4 : Int) * 540831305238126149678377466391130944400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 822426321287020562869247366851820604267950917 rfl
  have hBridge42 : (q11EdgeS004G022082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (540831305238126149678377466391130944400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 540831305238126149678377466391130944399999999 rfl
  have hInt45 : (2 : Int) * 540831305238126149678377466391130944400000000 ≤ (446966299888494678614754166237567724444016361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 259236289189231736487507565930441284532049083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G022082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G022082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G022082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 446966299888494678614754166237567724444016361 : Int) - (Nat.log2 33801956577382884354898591649445684025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G022082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G022082F01LogDown_exact : rdn (q11EdgeS004G022082F01LogArgument / pow2z q11EdgeS004G022082F01LogK) = q11EdgeS004G022082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G022082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G022082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F01LogArgument = N3.frac (446966299888494678614754166237567724444016361) (33801956577382884354898591649445684025000000) := rfl
  have hInt10 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (540831305238126149678377466391130944400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (446966299888494678614754166237567724444016361 : Int) * 1 * (540831305238126149678377466391130944400000000 : Int) = (446966299888494678614754166237567724444016361 : Int) * 33801956577382884354898591649445684025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F01LogArgument / pow2z q11EdgeS004G022082F01LogK) = N3.frac (446966299888494678614754166237567724444016361) (540831305238126149678377466391130944400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (540831305238126149678377466391130944400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (908683796946 : Int) * 540831305238126149678377466391130944400000000 ≤ (446966299888494678614754166237567724444016361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 372983006142777253045419730013837863886043136 rfl
  have hInt18 : (446966299888494678614754166237567724444016361 : Int) * 1099511627776 < ((908683796946 : Int)+1) * 540831305238126149678377466391130944400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167848299095348896632957736377293080513956863 rfl
  have hBridge19 : (rdn (q11EdgeS004G022082F01LogArgument / pow2z q11EdgeS004G022082F01LogK)) = N3.frac (908683796946) 1099511627776 := root129_rdn_cert (908683796946 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082F01LogDown = N3.frac (454341898473) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (908683796946 : Int) * 549755813888 = (454341898473 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G022082F01LogArgument / pow2z q11EdgeS004G022082F01LogK)) = q11EdgeS004G022082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082F01LogUp_exact : rup (q11EdgeS004G022082F01LogArgument / pow2z q11EdgeS004G022082F01LogK) = q11EdgeS004G022082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G022082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G022082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F01LogArgument = N3.frac (446966299888494678614754166237567724444016361) (33801956577382884354898591649445684025000000) := rfl
  have hInt10 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (540831305238126149678377466391130944400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (446966299888494678614754166237567724444016361 : Int) * 1 * (540831305238126149678377466391130944400000000 : Int) = (446966299888494678614754166237567724444016361 : Int) * 33801956577382884354898591649445684025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F01LogArgument / pow2z q11EdgeS004G022082F01LogK) = N3.frac (446966299888494678614754166237567724444016361) (540831305238126149678377466391130944400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (540831305238126149678377466391130944400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((908683796947 : Int)-1) * 540831305238126149678377466391130944400000000 < (446966299888494678614754166237567724444016361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372983006142777253045419730013837863886043135 rfl
  have hInt18 : (446966299888494678614754166237567724444016361 : Int) * 1099511627776 ≤ (908683796947 : Int) * 540831305238126149678377466391130944400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167848299095348896632957736377293080513956864 rfl
  have hBridge19 : (rup (q11EdgeS004G022082F01LogArgument / pow2z q11EdgeS004G022082F01LogK)) = N3.frac (908683796947) 1099511627776 := root129_rup_cert (908683796947 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082F01LogUp = N3.frac (908683796947) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (908683796947 : Int) * 1099511627776 = (908683796947 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G022082F01LogArgument / pow2z q11EdgeS004G022082F01LogK)) = q11EdgeS004G022082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082F01LogY_exact : logCoordinate q11EdgeS004G022082F01LogDown = q11EdgeS004G022082F01LogY := by
  have hBridge1 : q11EdgeS004G022082F01LogDown = N3.frac (454341898473) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((454341898473 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-95413915415 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G022082F01LogDown - (1 : Rat)) = N3.frac (-95413915415) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((454341898473 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1004097712361 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G022082F01LogDown + (1 : Rat)) = N3.frac (1004097712361) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-95413915415 : Int) * 549755813888 * (1004097712361 : Int) = (-95413915415 : Int) * 549755813888 * (1004097712361 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G022082F01LogDown - (1 : Rat)) / (q11EdgeS004G022082F01LogDown + (1 : Rat))) = N3.frac (-95413915415) (1004097712361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G022082F01LogDown = ((q11EdgeS004G022082F01LogDown - (1 : Rat)) / (q11EdgeS004G022082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G022082F01LogDown = N3.frac (-95413915415) (1004097712361) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G022082F01LogY = N3.frac (-95413915415) (1004097712361) := rfl
  have hInt23 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-95413915415 : Int) * 1004097712361 = (-95413915415 : Int) * 1004097712361 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G022082F01LogDown = q11EdgeS004G022082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G022082F01LogH0 : Rat := ((103444473027316995520932142947340703031747551353964582700358586521938444249582226240214996705373745237712630352580143389924 : Rat) / 103132363543243301757816770521838140822118941985371453504322613394625672271712717415257670991279682299756500482920456284499)
def q11EdgeS004G022082F01LogH1 : Rat := ((34283371898218316096005995022170871947809832023944840394756443701392343513786120544147246369965953 : Rat) / 102292316944566704405411900860458527079604532001286630348487510984429957330924527424696069215984419)
def q11EdgeS004G022082F01LogH2 : Rat := ((102118129318157899208694288917252405352912265607139438738852597526361052064 : Rat) / 507295563991426487652617939443602710152995521193977047152878498678534389695)
def q11EdgeS004G022082F01LogH3 : Rat := ((101344667262781123485642950033530962041359103927759 : Rat) / 704428867592813151792106851674771581937247883171413)
def q11EdgeS004G022082F01LogH4 : Rat := ((11172268712947915385737556 : Rat) / 99813009380890755727237779)
def q11EdgeS004G022082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082F01LogP1 : Rat := ((9103815254820774622225 : Rat) / 1008212215968593492194321)
def q11EdgeS004G022082F01LogP2 : Rat := ((82879452193907445568489755820788591463950625 : Rat) / 1016491872428301806337816524783220175955624651041)
def q11EdgeS004G022082F01LogP3 : Rat := ((754519221194083719895261071867122398976278141938247683940427640625 : Rat) / 1024839523215003005358824120088086283137364689280761711419956562986938161)
def q11EdgeS004G022082F01LogP4 : Rat := ((6869003595962189692472616306978354779714800895141786809772926154069790789888932437890625 : Rat) / 1033255726712794993994059604651096233127318505063501316651388999842726841726510378027233022383681)
def q11EdgeS004G022082F01LogP5 : Rat := ((62534139722339339161111806092981693466908947934337092049577853304238976975719026775699952330011976010244140625 : Rat) / 1041741045891346482402189601230688291132514565508802560649723367622481538098108256719774454457370528280368691746671275601)
def q11EdgeS004G022082F01LogP6 : Rat := ((569299255151326635325977661401994574383752327112852751258226706004502414969418877897017919748605657388358755825529991001504150390625 : Rat) / 1050296048343554683957233802457264682086273123583695928838524627450414763189974638028978386963883462242573436612141430262909100974371897638061921)
theorem q11EdgeS004G022082F01LogH6_exact : hsum (q11EdgeS004G022082F01LogY ^ 2) 6 0 = q11EdgeS004G022082F01LogH6 := by
  have hBridge1 : q11EdgeS004G022082F01LogY = N3.frac (-95413915415) (1004097712361) := rfl
  have hInt2 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-95413915415 : Int) * (-95413915415 : Int) * (1008212215968593492194321 : Int) = (9103815254820774622225 : Int) * 1004097712361 * 1004097712361 := rfl
  have hBridge6 : (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) = N3.frac (9103815254820774622225) (1008212215968593492194321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F01LogY ^ 2) = (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) := pow_two q11EdgeS004G022082F01LogY
  have hBridge8 : (q11EdgeS004G022082F01LogY ^ 2) = N3.frac (9103815254820774622225) (1008212215968593492194321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G022082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G022082F01LogH5_exact : hsum (q11EdgeS004G022082F01LogY ^ 2) 5 1 = q11EdgeS004G022082F01LogH5 := by
  have hBridge1 : q11EdgeS004G022082F01LogY = N3.frac (-95413915415) (1004097712361) := rfl
  have hInt2 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-95413915415 : Int) * (-95413915415 : Int) * (1008212215968593492194321 : Int) = (9103815254820774622225 : Int) * 1004097712361 * 1004097712361 := rfl
  have hBridge6 : (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) = N3.frac (9103815254820774622225) (1008212215968593492194321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F01LogY ^ 2) = (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) := pow_two q11EdgeS004G022082F01LogY
  have hBridge8 : (q11EdgeS004G022082F01LogY ^ 2) = N3.frac (9103815254820774622225) (1008212215968593492194321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9103815254820774622225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1008212215968593492194321 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G022082F01LogY ^ 2) * q11EdgeS004G022082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082F01LogY ^ 2) * q11EdgeS004G022082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082F01LogY ^ 2) * q11EdgeS004G022082F01LogH6)) = q11EdgeS004G022082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F01LogY ^ 2) 5 0 q11EdgeS004G022082F01LogH6 q11EdgeS004G022082F01LogH5 q11EdgeS004G022082F01LogH6_exact hBridge32
theorem q11EdgeS004G022082F01LogH4_exact : hsum (q11EdgeS004G022082F01LogY ^ 2) 4 2 = q11EdgeS004G022082F01LogH4 := by
  have hBridge1 : q11EdgeS004G022082F01LogY = N3.frac (-95413915415) (1004097712361) := rfl
  have hInt2 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-95413915415 : Int) * (-95413915415 : Int) * (1008212215968593492194321 : Int) = (9103815254820774622225 : Int) * 1004097712361 * 1004097712361 := rfl
  have hBridge6 : (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) = N3.frac (9103815254820774622225) (1008212215968593492194321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F01LogY ^ 2) = (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) := pow_two q11EdgeS004G022082F01LogY
  have hBridge8 : (q11EdgeS004G022082F01LogY ^ 2) = N3.frac (9103815254820774622225) (1008212215968593492194321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F01LogH4 = N3.frac (11172268712947915385737556) (99813009380890755727237779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11090334375654528414137531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9103815254820774622225 : Int) * (1 : Int) * (11090334375654528414137531 : Int) = (9103815254820774622225 : Int) * 1008212215968593492194321 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G022082F01LogY ^ 2) * q11EdgeS004G022082F01LogH5) = N3.frac (9103815254820774622225) (11090334375654528414137531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11090334375654528414137531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99813009380890755727237779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11090334375654528414137531 + (9103815254820774622225 : Int) * 9) * (99813009380890755727237779 : Int) = (11172268712947915385737556 : Int) * 9 * 11090334375654528414137531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082F01LogY ^ 2) * q11EdgeS004G022082F01LogH5)) = N3.frac (11172268712947915385737556) (99813009380890755727237779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99813009380890755727237779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99813009380890755727237779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11172268712947915385737556 : Int) * 99813009380890755727237779 = (11172268712947915385737556 : Int) * 99813009380890755727237779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082F01LogY ^ 2) * q11EdgeS004G022082F01LogH5)) = q11EdgeS004G022082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F01LogY ^ 2) 4 1 q11EdgeS004G022082F01LogH5 q11EdgeS004G022082F01LogH4 q11EdgeS004G022082F01LogH5_exact hBridge32
theorem q11EdgeS004G022082F01LogH3_exact : hsum (q11EdgeS004G022082F01LogY ^ 2) 3 3 = q11EdgeS004G022082F01LogH3 := by
  have hBridge1 : q11EdgeS004G022082F01LogY = N3.frac (-95413915415) (1004097712361) := rfl
  have hInt2 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-95413915415 : Int) * (-95413915415 : Int) * (1008212215968593492194321 : Int) = (9103815254820774622225 : Int) * 1004097712361 * 1004097712361 := rfl
  have hBridge6 : (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) = N3.frac (9103815254820774622225) (1008212215968593492194321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F01LogY ^ 2) = (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) := pow_two q11EdgeS004G022082F01LogY
  have hBridge8 : (q11EdgeS004G022082F01LogY ^ 2) = N3.frac (9103815254820774622225) (1008212215968593492194321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F01LogH3 = N3.frac (101344667262781123485642950033530962041359103927759) (704428867592813151792106851674771581937247883171413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F01LogH4 = N3.frac (11172268712947915385737556) (99813009380890755727237779) := rfl
  have hInt19 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99813009380890755727237779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100632695370401878827443835953538797419606840453059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9103815254820774622225 : Int) * (11172268712947915385737556 : Int) * (100632695370401878827443835953538797419606840453059 : Int) = (101710270339892094028444868570309231678894782100 : Int) * 1008212215968593492194321 * 99813009380890755727237779 := rfl
  have hBridge23 : ((q11EdgeS004G022082F01LogY ^ 2) * q11EdgeS004G022082F01LogH4) = N3.frac (101710270339892094028444868570309231678894782100) (100632695370401878827443835953538797419606840453059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100632695370401878827443835953538797419606840453059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (704428867592813151792106851674771581937247883171413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 100632695370401878827443835953538797419606840453059 + (101710270339892094028444868570309231678894782100 : Int) * 7) * (704428867592813151792106851674771581937247883171413 : Int) = (101344667262781123485642950033530962041359103927759 : Int) * 7 * 100632695370401878827443835953538797419606840453059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082F01LogY ^ 2) * q11EdgeS004G022082F01LogH4)) = N3.frac (101344667262781123485642950033530962041359103927759) (704428867592813151792106851674771581937247883171413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (704428867592813151792106851674771581937247883171413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (704428867592813151792106851674771581937247883171413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101344667262781123485642950033530962041359103927759 : Int) * 704428867592813151792106851674771581937247883171413 = (101344667262781123485642950033530962041359103927759 : Int) * 704428867592813151792106851674771581937247883171413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082F01LogY ^ 2) * q11EdgeS004G022082F01LogH4)) = q11EdgeS004G022082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F01LogY ^ 2) 3 2 q11EdgeS004G022082F01LogH4 q11EdgeS004G022082F01LogH3 q11EdgeS004G022082F01LogH4_exact hBridge32
theorem q11EdgeS004G022082F01LogH2_exact : hsum (q11EdgeS004G022082F01LogY ^ 2) 2 4 = q11EdgeS004G022082F01LogH2 := by
  have hBridge1 : q11EdgeS004G022082F01LogY = N3.frac (-95413915415) (1004097712361) := rfl
  have hInt2 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-95413915415 : Int) * (-95413915415 : Int) * (1008212215968593492194321 : Int) = (9103815254820774622225 : Int) * 1004097712361 * 1004097712361 := rfl
  have hBridge6 : (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) = N3.frac (9103815254820774622225) (1008212215968593492194321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F01LogY ^ 2) = (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) := pow_two q11EdgeS004G022082F01LogY
  have hBridge8 : (q11EdgeS004G022082F01LogY ^ 2) = N3.frac (9103815254820774622225) (1008212215968593492194321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F01LogH2 = N3.frac (102118129318157899208694288917252405352912265607139438738852597526361052064) (507295563991426487652617939443602710152995521193977047152878498678534389695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F01LogH3 = N3.frac (101344667262781123485642950033530962041359103927759) (704428867592813151792106851674771581937247883171413) := rfl
  have hInt19 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (704428867592813151792106851674771581937247883171413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101459112798285297530523587888720542030599104238795409430575699735706877939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9103815254820774622225 : Int) * (101344667262781123485642950033530962041359103927759 : Int) * (101459112798285297530523587888720542030599104238795409430575699735706877939 : Int) = (131803303974520335634140205706372664462632273668805861655379558130834825 : Int) * 1008212215968593492194321 * 704428867592813151792106851674771581937247883171413 := rfl
  have hBridge23 : ((q11EdgeS004G022082F01LogY ^ 2) * q11EdgeS004G022082F01LogH3) = N3.frac (131803303974520335634140205706372664462632273668805861655379558130834825) (101459112798285297530523587888720542030599104238795409430575699735706877939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101459112798285297530523587888720542030599104238795409430575699735706877939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (507295563991426487652617939443602710152995521193977047152878498678534389695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 101459112798285297530523587888720542030599104238795409430575699735706877939 + (131803303974520335634140205706372664462632273668805861655379558130834825 : Int) * 5) * (507295563991426487652617939443602710152995521193977047152878498678534389695 : Int) = (102118129318157899208694288917252405352912265607139438738852597526361052064 : Int) * 5 * 101459112798285297530523587888720542030599104238795409430575699735706877939 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082F01LogY ^ 2) * q11EdgeS004G022082F01LogH3)) = N3.frac (102118129318157899208694288917252405352912265607139438738852597526361052064) (507295563991426487652617939443602710152995521193977047152878498678534389695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (507295563991426487652617939443602710152995521193977047152878498678534389695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (507295563991426487652617939443602710152995521193977047152878498678534389695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102118129318157899208694288917252405352912265607139438738852597526361052064 : Int) * 507295563991426487652617939443602710152995521193977047152878498678534389695 = (102118129318157899208694288917252405352912265607139438738852597526361052064 : Int) * 507295563991426487652617939443602710152995521193977047152878498678534389695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082F01LogY ^ 2) * q11EdgeS004G022082F01LogH3)) = q11EdgeS004G022082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F01LogY ^ 2) 2 3 q11EdgeS004G022082F01LogH3 q11EdgeS004G022082F01LogH2 q11EdgeS004G022082F01LogH3_exact hBridge32
theorem q11EdgeS004G022082F01LogH1_exact : hsum (q11EdgeS004G022082F01LogY ^ 2) 1 5 = q11EdgeS004G022082F01LogH1 := by
  have hBridge1 : q11EdgeS004G022082F01LogY = N3.frac (-95413915415) (1004097712361) := rfl
  have hInt2 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-95413915415 : Int) * (-95413915415 : Int) * (1008212215968593492194321 : Int) = (9103815254820774622225 : Int) * 1004097712361 * 1004097712361 := rfl
  have hBridge6 : (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) = N3.frac (9103815254820774622225) (1008212215968593492194321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F01LogY ^ 2) = (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) := pow_two q11EdgeS004G022082F01LogY
  have hBridge8 : (q11EdgeS004G022082F01LogY ^ 2) = N3.frac (9103815254820774622225) (1008212215968593492194321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F01LogH1 = N3.frac (34283371898218316096005995022170871947809832023944840394756443701392343513786120544147246369965953) (102292316944566704405411900860458527079604532001286630348487510984429957330924527424696069215984419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F01LogH2 = N3.frac (102118129318157899208694288917252405352912265607139438738852597526361052064) (507295563991426487652617939443602710152995521193977047152878498678534389695) := rfl
  have hInt19 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (507295563991426487652617939443602710152995521193977047152878498678534389695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102292316944566704405411900860458527079604532001286630348487510984429957330924527424696069215984419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9103815254820774622225 : Int) * (102118129318157899208694288917252405352912265607139438738852597526361052064 : Int) * (102292316944566704405411900860458527079604532001286630348487510984429957330924527424696069215984419 : Int) = (185932916696081294202028068684696254608321356849296945260606706582357736811278069248556631304480 : Int) * 1008212215968593492194321 * 507295563991426487652617939443602710152995521193977047152878498678534389695 := rfl
  have hBridge23 : ((q11EdgeS004G022082F01LogY ^ 2) * q11EdgeS004G022082F01LogH2) = N3.frac (185932916696081294202028068684696254608321356849296945260606706582357736811278069248556631304480) (102292316944566704405411900860458527079604532001286630348487510984429957330924527424696069215984419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102292316944566704405411900860458527079604532001286630348487510984429957330924527424696069215984419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (102292316944566704405411900860458527079604532001286630348487510984429957330924527424696069215984419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 102292316944566704405411900860458527079604532001286630348487510984429957330924527424696069215984419 + (185932916696081294202028068684696254608321356849296945260606706582357736811278069248556631304480 : Int) * 3) * (102292316944566704405411900860458527079604532001286630348487510984429957330924527424696069215984419 : Int) = (34283371898218316096005995022170871947809832023944840394756443701392343513786120544147246369965953 : Int) * 3 * 102292316944566704405411900860458527079604532001286630348487510984429957330924527424696069215984419 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082F01LogY ^ 2) * q11EdgeS004G022082F01LogH2)) = N3.frac (34283371898218316096005995022170871947809832023944840394756443701392343513786120544147246369965953) (102292316944566704405411900860458527079604532001286630348487510984429957330924527424696069215984419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102292316944566704405411900860458527079604532001286630348487510984429957330924527424696069215984419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (102292316944566704405411900860458527079604532001286630348487510984429957330924527424696069215984419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34283371898218316096005995022170871947809832023944840394756443701392343513786120544147246369965953 : Int) * 102292316944566704405411900860458527079604532001286630348487510984429957330924527424696069215984419 = (34283371898218316096005995022170871947809832023944840394756443701392343513786120544147246369965953 : Int) * 102292316944566704405411900860458527079604532001286630348487510984429957330924527424696069215984419 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082F01LogY ^ 2) * q11EdgeS004G022082F01LogH2)) = q11EdgeS004G022082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F01LogY ^ 2) 1 4 q11EdgeS004G022082F01LogH2 q11EdgeS004G022082F01LogH1 q11EdgeS004G022082F01LogH2_exact hBridge32
theorem q11EdgeS004G022082F01LogH0_exact : hsum (q11EdgeS004G022082F01LogY ^ 2) 0 6 = q11EdgeS004G022082F01LogH0 := by
  have hBridge1 : q11EdgeS004G022082F01LogY = N3.frac (-95413915415) (1004097712361) := rfl
  have hInt2 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-95413915415 : Int) * (-95413915415 : Int) * (1008212215968593492194321 : Int) = (9103815254820774622225 : Int) * 1004097712361 * 1004097712361 := rfl
  have hBridge6 : (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) = N3.frac (9103815254820774622225) (1008212215968593492194321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F01LogY ^ 2) = (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) := pow_two q11EdgeS004G022082F01LogY
  have hBridge8 : (q11EdgeS004G022082F01LogY ^ 2) = N3.frac (9103815254820774622225) (1008212215968593492194321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F01LogH0 = N3.frac (103444473027316995520932142947340703031747551353964582700358586521938444249582226240214996705373745237712630352580143389924) (103132363543243301757816770521838140822118941985371453504322613394625672271712717415257670991279682299756500482920456284499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F01LogH1 = N3.frac (34283371898218316096005995022170871947809832023944840394756443701392343513786120544147246369965953) (102292316944566704405411900860458527079604532001286630348487510984429957330924527424696069215984419) := rfl
  have hInt19 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (102292316944566704405411900860458527079604532001286630348487510984429957330924527424696069215984419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (103132363543243301757816770521838140822118941985371453504322613394625672271712717415257670991279682299756500482920456284499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9103815254820774622225 : Int) * (34283371898218316096005995022170871947809832023944840394756443701392343513786120544147246369965953 : Int) * (103132363543243301757816770521838140822118941985371453504322613394625672271712717415257670991279682299756500482920456284499 : Int) = (312109484073693763115372425502562209628609368593129196035973127312771977869508824957325714094062937956129869659687105425 : Int) * 1008212215968593492194321 * 102292316944566704405411900860458527079604532001286630348487510984429957330924527424696069215984419 := rfl
  have hBridge23 : ((q11EdgeS004G022082F01LogY ^ 2) * q11EdgeS004G022082F01LogH1) = N3.frac (312109484073693763115372425502562209628609368593129196035973127312771977869508824957325714094062937956129869659687105425) (103132363543243301757816770521838140822118941985371453504322613394625672271712717415257670991279682299756500482920456284499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (103132363543243301757816770521838140822118941985371453504322613394625672271712717415257670991279682299756500482920456284499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (103132363543243301757816770521838140822118941985371453504322613394625672271712717415257670991279682299756500482920456284499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 103132363543243301757816770521838140822118941985371453504322613394625672271712717415257670991279682299756500482920456284499 + (312109484073693763115372425502562209628609368593129196035973127312771977869508824957325714094062937956129869659687105425 : Int) * 1) * (103132363543243301757816770521838140822118941985371453504322613394625672271712717415257670991279682299756500482920456284499 : Int) = (103444473027316995520932142947340703031747551353964582700358586521938444249582226240214996705373745237712630352580143389924 : Int) * 1 * 103132363543243301757816770521838140822118941985371453504322613394625672271712717415257670991279682299756500482920456284499 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082F01LogY ^ 2) * q11EdgeS004G022082F01LogH1)) = N3.frac (103444473027316995520932142947340703031747551353964582700358586521938444249582226240214996705373745237712630352580143389924) (103132363543243301757816770521838140822118941985371453504322613394625672271712717415257670991279682299756500482920456284499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (103132363543243301757816770521838140822118941985371453504322613394625672271712717415257670991279682299756500482920456284499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (103132363543243301757816770521838140822118941985371453504322613394625672271712717415257670991279682299756500482920456284499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (103444473027316995520932142947340703031747551353964582700358586521938444249582226240214996705373745237712630352580143389924 : Int) * 103132363543243301757816770521838140822118941985371453504322613394625672271712717415257670991279682299756500482920456284499 = (103444473027316995520932142947340703031747551353964582700358586521938444249582226240214996705373745237712630352580143389924 : Int) * 103132363543243301757816770521838140822118941985371453504322613394625672271712717415257670991279682299756500482920456284499 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082F01LogY ^ 2) * q11EdgeS004G022082F01LogH1)) = q11EdgeS004G022082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F01LogY ^ 2) 0 5 q11EdgeS004G022082F01LogH1 q11EdgeS004G022082F01LogH0 q11EdgeS004G022082F01LogH1_exact hBridge32
theorem q11EdgeS004G022082F01LogP0_exact : (q11EdgeS004G022082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G022082F01LogP0 := by
  have hBridge1 : q11EdgeS004G022082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G022082F01LogP1_exact : (q11EdgeS004G022082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G022082F01LogP1 := by
  have hBridge1 : q11EdgeS004G022082F01LogP1 = N3.frac (9103815254820774622225) (1008212215968593492194321) := rfl
  have hBridge2 : q11EdgeS004G022082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082F01LogY = N3.frac (-95413915415) (1004097712361) := rfl
  have hInt4 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-95413915415 : Int) * (-95413915415 : Int) * (1008212215968593492194321 : Int) = (9103815254820774622225 : Int) * 1004097712361 * 1004097712361 := rfl
  have hBridge8 : (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) = N3.frac (9103815254820774622225) (1008212215968593492194321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F01LogY ^ 2) = (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) := pow_two q11EdgeS004G022082F01LogY
  have hBridge10 : (q11EdgeS004G022082F01LogY ^ 2) = N3.frac (9103815254820774622225) (1008212215968593492194321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9103815254820774622225 : Int) * (1008212215968593492194321 : Int) = (9103815254820774622225 : Int) * 1 * 1008212215968593492194321 := rfl
  have hBridge15 : (q11EdgeS004G022082F01LogP0 * (q11EdgeS004G022082F01LogY ^ 2)) = N3.frac (9103815254820774622225) (1008212215968593492194321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9103815254820774622225 : Int) * 1008212215968593492194321 = (9103815254820774622225 : Int) * 1008212215968593492194321 := rfl
  have hBridge19 : (q11EdgeS004G022082F01LogP0 * (q11EdgeS004G022082F01LogY ^ 2)) = q11EdgeS004G022082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F01LogY ^ 2) 0 q11EdgeS004G022082F01LogP0 q11EdgeS004G022082F01LogP1 q11EdgeS004G022082F01LogP0_exact hBridge19
theorem q11EdgeS004G022082F01LogP2_exact : (q11EdgeS004G022082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G022082F01LogP2 := by
  have hBridge1 : q11EdgeS004G022082F01LogP2 = N3.frac (82879452193907445568489755820788591463950625) (1016491872428301806337816524783220175955624651041) := rfl
  have hBridge2 : q11EdgeS004G022082F01LogP1 = N3.frac (9103815254820774622225) (1008212215968593492194321) := rfl
  have hBridge3 : q11EdgeS004G022082F01LogY = N3.frac (-95413915415) (1004097712361) := rfl
  have hInt4 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-95413915415 : Int) * (-95413915415 : Int) * (1008212215968593492194321 : Int) = (9103815254820774622225 : Int) * 1004097712361 * 1004097712361 := rfl
  have hBridge8 : (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) = N3.frac (9103815254820774622225) (1008212215968593492194321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F01LogY ^ 2) = (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) := pow_two q11EdgeS004G022082F01LogY
  have hBridge10 : (q11EdgeS004G022082F01LogY ^ 2) = N3.frac (9103815254820774622225) (1008212215968593492194321) := hBridge9.trans hBridge8
  have hInt11 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1016491872428301806337816524783220175955624651041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9103815254820774622225 : Int) * (9103815254820774622225 : Int) * (1016491872428301806337816524783220175955624651041 : Int) = (82879452193907445568489755820788591463950625 : Int) * 1008212215968593492194321 * 1008212215968593492194321 := rfl
  have hBridge15 : (q11EdgeS004G022082F01LogP1 * (q11EdgeS004G022082F01LogY ^ 2)) = N3.frac (82879452193907445568489755820788591463950625) (1016491872428301806337816524783220175955624651041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1016491872428301806337816524783220175955624651041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1016491872428301806337816524783220175955624651041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82879452193907445568489755820788591463950625 : Int) * 1016491872428301806337816524783220175955624651041 = (82879452193907445568489755820788591463950625 : Int) * 1016491872428301806337816524783220175955624651041 := rfl
  have hBridge19 : (q11EdgeS004G022082F01LogP1 * (q11EdgeS004G022082F01LogY ^ 2)) = q11EdgeS004G022082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F01LogY ^ 2) 1 q11EdgeS004G022082F01LogP1 q11EdgeS004G022082F01LogP2 q11EdgeS004G022082F01LogP1_exact hBridge19
theorem q11EdgeS004G022082F01LogP3_exact : (q11EdgeS004G022082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G022082F01LogP3 := by
  have hBridge1 : q11EdgeS004G022082F01LogP3 = N3.frac (754519221194083719895261071867122398976278141938247683940427640625) (1024839523215003005358824120088086283137364689280761711419956562986938161) := rfl
  have hBridge2 : q11EdgeS004G022082F01LogP2 = N3.frac (82879452193907445568489755820788591463950625) (1016491872428301806337816524783220175955624651041) := rfl
  have hBridge3 : q11EdgeS004G022082F01LogY = N3.frac (-95413915415) (1004097712361) := rfl
  have hInt4 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-95413915415 : Int) * (-95413915415 : Int) * (1008212215968593492194321 : Int) = (9103815254820774622225 : Int) * 1004097712361 * 1004097712361 := rfl
  have hBridge8 : (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) = N3.frac (9103815254820774622225) (1008212215968593492194321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F01LogY ^ 2) = (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) := pow_two q11EdgeS004G022082F01LogY
  have hBridge10 : (q11EdgeS004G022082F01LogY ^ 2) = N3.frac (9103815254820774622225) (1008212215968593492194321) := hBridge9.trans hBridge8
  have hInt11 : (1016491872428301806337816524783220175955624651041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1024839523215003005358824120088086283137364689280761711419956562986938161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82879452193907445568489755820788591463950625 : Int) * (9103815254820774622225 : Int) * (1024839523215003005358824120088086283137364689280761711419956562986938161 : Int) = (754519221194083719895261071867122398976278141938247683940427640625 : Int) * 1016491872428301806337816524783220175955624651041 * 1008212215968593492194321 := rfl
  have hBridge15 : (q11EdgeS004G022082F01LogP2 * (q11EdgeS004G022082F01LogY ^ 2)) = N3.frac (754519221194083719895261071867122398976278141938247683940427640625) (1024839523215003005358824120088086283137364689280761711419956562986938161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1024839523215003005358824120088086283137364689280761711419956562986938161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1024839523215003005358824120088086283137364689280761711419956562986938161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (754519221194083719895261071867122398976278141938247683940427640625 : Int) * 1024839523215003005358824120088086283137364689280761711419956562986938161 = (754519221194083719895261071867122398976278141938247683940427640625 : Int) * 1024839523215003005358824120088086283137364689280761711419956562986938161 := rfl
  have hBridge19 : (q11EdgeS004G022082F01LogP2 * (q11EdgeS004G022082F01LogY ^ 2)) = q11EdgeS004G022082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F01LogY ^ 2) 2 q11EdgeS004G022082F01LogP2 q11EdgeS004G022082F01LogP3 q11EdgeS004G022082F01LogP2_exact hBridge19
theorem q11EdgeS004G022082F01LogP4_exact : (q11EdgeS004G022082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G022082F01LogP4 := by
  have hBridge1 : q11EdgeS004G022082F01LogP4 = N3.frac (6869003595962189692472616306978354779714800895141786809772926154069790789888932437890625) (1033255726712794993994059604651096233127318505063501316651388999842726841726510378027233022383681) := rfl
  have hBridge2 : q11EdgeS004G022082F01LogP3 = N3.frac (754519221194083719895261071867122398976278141938247683940427640625) (1024839523215003005358824120088086283137364689280761711419956562986938161) := rfl
  have hBridge3 : q11EdgeS004G022082F01LogY = N3.frac (-95413915415) (1004097712361) := rfl
  have hInt4 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-95413915415 : Int) * (-95413915415 : Int) * (1008212215968593492194321 : Int) = (9103815254820774622225 : Int) * 1004097712361 * 1004097712361 := rfl
  have hBridge8 : (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) = N3.frac (9103815254820774622225) (1008212215968593492194321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F01LogY ^ 2) = (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) := pow_two q11EdgeS004G022082F01LogY
  have hBridge10 : (q11EdgeS004G022082F01LogY ^ 2) = N3.frac (9103815254820774622225) (1008212215968593492194321) := hBridge9.trans hBridge8
  have hInt11 : (1024839523215003005358824120088086283137364689280761711419956562986938161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1033255726712794993994059604651096233127318505063501316651388999842726841726510378027233022383681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (754519221194083719895261071867122398976278141938247683940427640625 : Int) * (9103815254820774622225 : Int) * (1033255726712794993994059604651096233127318505063501316651388999842726841726510378027233022383681 : Int) = (6869003595962189692472616306978354779714800895141786809772926154069790789888932437890625 : Int) * 1024839523215003005358824120088086283137364689280761711419956562986938161 * 1008212215968593492194321 := rfl
  have hBridge15 : (q11EdgeS004G022082F01LogP3 * (q11EdgeS004G022082F01LogY ^ 2)) = N3.frac (6869003595962189692472616306978354779714800895141786809772926154069790789888932437890625) (1033255726712794993994059604651096233127318505063501316651388999842726841726510378027233022383681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1033255726712794993994059604651096233127318505063501316651388999842726841726510378027233022383681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1033255726712794993994059604651096233127318505063501316651388999842726841726510378027233022383681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6869003595962189692472616306978354779714800895141786809772926154069790789888932437890625 : Int) * 1033255726712794993994059604651096233127318505063501316651388999842726841726510378027233022383681 = (6869003595962189692472616306978354779714800895141786809772926154069790789888932437890625 : Int) * 1033255726712794993994059604651096233127318505063501316651388999842726841726510378027233022383681 := rfl
  have hBridge19 : (q11EdgeS004G022082F01LogP3 * (q11EdgeS004G022082F01LogY ^ 2)) = q11EdgeS004G022082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F01LogY ^ 2) 3 q11EdgeS004G022082F01LogP3 q11EdgeS004G022082F01LogP4 q11EdgeS004G022082F01LogP3_exact hBridge19
theorem q11EdgeS004G022082F01LogP5_exact : (q11EdgeS004G022082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G022082F01LogP5 := by
  have hBridge1 : q11EdgeS004G022082F01LogP5 = N3.frac (62534139722339339161111806092981693466908947934337092049577853304238976975719026775699952330011976010244140625) (1041741045891346482402189601230688291132514565508802560649723367622481538098108256719774454457370528280368691746671275601) := rfl
  have hBridge2 : q11EdgeS004G022082F01LogP4 = N3.frac (6869003595962189692472616306978354779714800895141786809772926154069790789888932437890625) (1033255726712794993994059604651096233127318505063501316651388999842726841726510378027233022383681) := rfl
  have hBridge3 : q11EdgeS004G022082F01LogY = N3.frac (-95413915415) (1004097712361) := rfl
  have hInt4 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-95413915415 : Int) * (-95413915415 : Int) * (1008212215968593492194321 : Int) = (9103815254820774622225 : Int) * 1004097712361 * 1004097712361 := rfl
  have hBridge8 : (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) = N3.frac (9103815254820774622225) (1008212215968593492194321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F01LogY ^ 2) = (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) := pow_two q11EdgeS004G022082F01LogY
  have hBridge10 : (q11EdgeS004G022082F01LogY ^ 2) = N3.frac (9103815254820774622225) (1008212215968593492194321) := hBridge9.trans hBridge8
  have hInt11 : (1033255726712794993994059604651096233127318505063501316651388999842726841726510378027233022383681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1041741045891346482402189601230688291132514565508802560649723367622481538098108256719774454457370528280368691746671275601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6869003595962189692472616306978354779714800895141786809772926154069790789888932437890625 : Int) * (9103815254820774622225 : Int) * (1041741045891346482402189601230688291132514565508802560649723367622481538098108256719774454457370528280368691746671275601 : Int) = (62534139722339339161111806092981693466908947934337092049577853304238976975719026775699952330011976010244140625 : Int) * 1033255726712794993994059604651096233127318505063501316651388999842726841726510378027233022383681 * 1008212215968593492194321 := rfl
  have hBridge15 : (q11EdgeS004G022082F01LogP4 * (q11EdgeS004G022082F01LogY ^ 2)) = N3.frac (62534139722339339161111806092981693466908947934337092049577853304238976975719026775699952330011976010244140625) (1041741045891346482402189601230688291132514565508802560649723367622481538098108256719774454457370528280368691746671275601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1041741045891346482402189601230688291132514565508802560649723367622481538098108256719774454457370528280368691746671275601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1041741045891346482402189601230688291132514565508802560649723367622481538098108256719774454457370528280368691746671275601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62534139722339339161111806092981693466908947934337092049577853304238976975719026775699952330011976010244140625 : Int) * 1041741045891346482402189601230688291132514565508802560649723367622481538098108256719774454457370528280368691746671275601 = (62534139722339339161111806092981693466908947934337092049577853304238976975719026775699952330011976010244140625 : Int) * 1041741045891346482402189601230688291132514565508802560649723367622481538098108256719774454457370528280368691746671275601 := rfl
  have hBridge19 : (q11EdgeS004G022082F01LogP4 * (q11EdgeS004G022082F01LogY ^ 2)) = q11EdgeS004G022082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F01LogY ^ 2) 4 q11EdgeS004G022082F01LogP4 q11EdgeS004G022082F01LogP5 q11EdgeS004G022082F01LogP4_exact hBridge19
theorem q11EdgeS004G022082F01LogP6_exact : (q11EdgeS004G022082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G022082F01LogP6 := by
  have hBridge1 : q11EdgeS004G022082F01LogP6 = N3.frac (569299255151326635325977661401994574383752327112852751258226706004502414969418877897017919748605657388358755825529991001504150390625) (1050296048343554683957233802457264682086273123583695928838524627450414763189974638028978386963883462242573436612141430262909100974371897638061921) := rfl
  have hBridge2 : q11EdgeS004G022082F01LogP5 = N3.frac (62534139722339339161111806092981693466908947934337092049577853304238976975719026775699952330011976010244140625) (1041741045891346482402189601230688291132514565508802560649723367622481538098108256719774454457370528280368691746671275601) := rfl
  have hBridge3 : q11EdgeS004G022082F01LogY = N3.frac (-95413915415) (1004097712361) := rfl
  have hInt4 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-95413915415 : Int) * (-95413915415 : Int) * (1008212215968593492194321 : Int) = (9103815254820774622225 : Int) * 1004097712361 * 1004097712361 := rfl
  have hBridge8 : (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) = N3.frac (9103815254820774622225) (1008212215968593492194321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F01LogY ^ 2) = (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) := pow_two q11EdgeS004G022082F01LogY
  have hBridge10 : (q11EdgeS004G022082F01LogY ^ 2) = N3.frac (9103815254820774622225) (1008212215968593492194321) := hBridge9.trans hBridge8
  have hInt11 : (1041741045891346482402189601230688291132514565508802560649723367622481538098108256719774454457370528280368691746671275601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1050296048343554683957233802457264682086273123583695928838524627450414763189974638028978386963883462242573436612141430262909100974371897638061921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62534139722339339161111806092981693466908947934337092049577853304238976975719026775699952330011976010244140625 : Int) * (9103815254820774622225 : Int) * (1050296048343554683957233802457264682086273123583695928838524627450414763189974638028978386963883462242573436612141430262909100974371897638061921 : Int) = (569299255151326635325977661401994574383752327112852751258226706004502414969418877897017919748605657388358755825529991001504150390625 : Int) * 1041741045891346482402189601230688291132514565508802560649723367622481538098108256719774454457370528280368691746671275601 * 1008212215968593492194321 := rfl
  have hBridge15 : (q11EdgeS004G022082F01LogP5 * (q11EdgeS004G022082F01LogY ^ 2)) = N3.frac (569299255151326635325977661401994574383752327112852751258226706004502414969418877897017919748605657388358755825529991001504150390625) (1050296048343554683957233802457264682086273123583695928838524627450414763189974638028978386963883462242573436612141430262909100974371897638061921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1050296048343554683957233802457264682086273123583695928838524627450414763189974638028978386963883462242573436612141430262909100974371897638061921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1050296048343554683957233802457264682086273123583695928838524627450414763189974638028978386963883462242573436612141430262909100974371897638061921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (569299255151326635325977661401994574383752327112852751258226706004502414969418877897017919748605657388358755825529991001504150390625 : Int) * 1050296048343554683957233802457264682086273123583695928838524627450414763189974638028978386963883462242573436612141430262909100974371897638061921 = (569299255151326635325977661401994574383752327112852751258226706004502414969418877897017919748605657388358755825529991001504150390625 : Int) * 1050296048343554683957233802457264682086273123583695928838524627450414763189974638028978386963883462242573436612141430262909100974371897638061921 := rfl
  have hBridge19 : (q11EdgeS004G022082F01LogP5 * (q11EdgeS004G022082F01LogY ^ 2)) = q11EdgeS004G022082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F01LogY ^ 2) 5 q11EdgeS004G022082F01LogP5 q11EdgeS004G022082F01LogP6 q11EdgeS004G022082F01LogP5_exact hBridge19
def q11EdgeS004G022082F01LogPositive : QI := ⟨((2838900003783 : Rat) / 1099511627776), ((2838900003785 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G022082F01LogPositive_exact : logPos q11EdgeS004G022082F01LogArgument q11EdgeS004G022082F01LogK = q11EdgeS004G022082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G022082F01LogArgument q11EdgeS004G022082F01LogK q11EdgeS004G022082F01LogDown q11EdgeS004G022082F01LogUp q11EdgeS004G022082F01LogY q11EdgeS004G022082F01LogH0 q11EdgeS004G022082F01LogP6 q11EdgeS004G022082F01LogPositive
    q11EdgeS004G022082F01LogDown_exact q11EdgeS004G022082F01LogUp_exact q11EdgeS004G022082F01LogY_exact q11EdgeS004G022082F01LogH0_exact q11EdgeS004G022082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F01LogDown = N3.frac (454341898473) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G022082F01LogUp = N3.frac (908683796947) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G022082F01LogY = N3.frac (-95413915415) (1004097712361) := rfl
  have hBridge7 : q11EdgeS004G022082F01LogH0 = N3.frac (103444473027316995520932142947340703031747551353964582700358586521938444249582226240214996705373745237712630352580143389924) (103132363543243301757816770521838140822118941985371453504322613394625672271712717415257670991279682299756500482920456284499) := rfl
  have hBridge8 : q11EdgeS004G022082F01LogP6 = N3.frac (569299255151326635325977661401994574383752327112852751258226706004502414969418877897017919748605657388358755825529991001504150390625) (1050296048343554683957233802457264682086273123583695928838524627450414763189974638028978386963883462242573436612141430262909100974371897638061921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (454341898473 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454341898472 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G022082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1004097712361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004097712360 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-95413915415 : Int) * 1 < (0 : Int) * 1004097712361 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95413915414 rfl
  have hBridge16 : q11EdgeS004G022082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G022082F01LogY) = N3.frac (95413915415) (1004097712361) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-95413915415) (1004097712361))
  have hInt18 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (103132363543243301757816770521838140822118941985371453504322613394625672271712717415257670991279682299756500482920456284499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (103554970304153595593460229330778577392206997476157151990523812934464654059948449568051072319700720177124365602239421907595751684992139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-95413915415 : Int) * (103444473027316995520932142947340703031747551353964582700358586521938444249582226240214996705373745237712630352580143389924 : Int) * (103554970304153595593460229330778577392206997476157151990523812934464654059948449568051072319700720177124365602239421907595751684992139 : Int) = (-9870042199577672795026153349132254638257794924520545418677786464573193761466331683571267167061034204072871980538243428414779899278460 : Int) * 1004097712361 * 103132363543243301757816770521838140822118941985371453504322613394625672271712717415257670991279682299756500482920456284499 := rfl
  have hBridge22 : (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogH0) = N3.frac (-9870042199577672795026153349132254638257794924520545418677786464573193761466331683571267167061034204072871980538243428414779899278460) (103554970304153595593460229330778577392206997476157151990523812934464654059948449568051072319700720177124365602239421907595751684992139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (103554970304153595593460229330778577392206997476157151990523812934464654059948449568051072319700720177124365602239421907595751684992139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (103554970304153595593460229330778577392206997476157151990523812934464654059948449568051072319700720177124365602239421907595751684992139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9870042199577672795026153349132254638257794924520545418677786464573193761466331683571267167061034204072871980538243428414779899278460 : Int) * (103554970304153595593460229330778577392206997476157151990523812934464654059948449568051072319700720177124365602239421907595751684992139 : Int) = (-19740084399155345590052306698264509276515589849041090837355572929146387522932663367142534334122068408145743961076486856829559798556920 : Int) * 1 * 103554970304153595593460229330778577392206997476157151990523812934464654059948449568051072319700720177124365602239421907595751684992139 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogH0)) = N3.frac (-19740084399155345590052306698264509276515589849041090837355572929146387522932663367142534334122068408145743961076486856829559798556920) (103554970304153595593460229330778577392206997476157151990523812934464654059948449568051072319700720177124365602239421907595751684992139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1050296048343554683957233802457264682086273123583695928838524627450414763189974638028978386963883462242573436612141430262909100974371897638061921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1054599859443561521560364807804960847748306780230626920264191626189321247679675084894506232376347208766368306563797252164377643077253978507224434037765105481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (95413915415 : Int) * (569299255151326635325977661401994574383752327112852751258226706004502414969418877897017919748605657388358755825529991001504150390625 : Int) * (1054599859443561521560364807804960847748306780230626920264191626189321247679675084894506232376347208766368306563797252164377643077253978507224434037765105481 : Int) = (54319070976831182608029383537189420632540270289455143567902477749607666031055362627370280875632718258243332134011757058963228143142532958984375 : Int) * 1004097712361 * 1050296048343554683957233802457264682086273123583695928838524627450414763189974638028978386963883462242573436612141430262909100974371897638061921 := rfl
  have hBridge32 : ((-q11EdgeS004G022082F01LogY) * q11EdgeS004G022082F01LogP6) = N3.frac (54319070976831182608029383537189420632540270289455143567902477749607666031055362627370280875632718258243332134011757058963228143142532958984375) (1054599859443561521560364807804960847748306780230626920264191626189321247679675084894506232376347208766368306563797252164377643077253978507224434037765105481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1004097712361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-95413915415 : Int) * (-95413915415 : Int) * (1008212215968593492194321 : Int) = (9103815254820774622225 : Int) * 1004097712361 * 1004097712361 := rfl
  have hBridge37 : (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) = N3.frac (9103815254820774622225) (1008212215968593492194321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G022082F01LogY ^ 2) = (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogY) := pow_two q11EdgeS004G022082F01LogY
  have hBridge39 : (q11EdgeS004G022082F01LogY ^ 2) = N3.frac (9103815254820774622225) (1008212215968593492194321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1008212215968593492194321 - (9103815254820774622225 : Int) * 1) * (1008212215968593492194321 : Int) = (999108400713772717572096 : Int) * 1 * 1008212215968593492194321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G022082F01LogY ^ 2)) = N3.frac (999108400713772717572096) (1008212215968593492194321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1054599859443561521560364807804960847748306780230626920264191626189321247679675084894506232376347208766368306563797252164377643077253978507224434037765105481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1008212215968593492194321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1045077179460051765855782957510057029879931777647059338389393428547778056676685756402082570109353873772671348033967152851382361978409161034037033673221472256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (999108400713772717572096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (54319070976831182608029383537189420632540270289455143567902477749607666031055362627370280875632718258243332134011757058963228143142532958984375 : Int) * 1008212215968593492194321 * (1045077179460051765855782957510057029879931777647059338389393428547778056676685756402082570109353873772671348033967152851382361978409161034037033673221472256 : Int) = (54319070976831182608029383537189420632540270289455143567902477749607666031055362627370280875632718258243332134011757058963228143142532958984375 : Int) * 1054599859443561521560364807804960847748306780230626920264191626189321247679675084894506232376347208766368306563797252164377643077253978507224434037765105481 * (999108400713772717572096 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G022082F01LogY) * q11EdgeS004G022082F01LogP6) / ((1 : Rat) - (q11EdgeS004G022082F01LogY ^ 2))) = N3.frac (54319070976831182608029383537189420632540270289455143567902477749607666031055362627370280875632718258243332134011757058963228143142532958984375) (1045077179460051765855782957510057029879931777647059338389393428547778056676685756402082570109353873772671348033967152851382361978409161034037033673221472256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1045077179460051765855782957510057029879931777647059338389393428547778056676685756402082570109353873772671348033967152851382361978409161034037033673221472256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (522538589730025882927891478755028514939965888823529669194696714273889028338342878201041285054676936886335674016983576425691180989204580517018516836610736128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (54319070976831182608029383537189420632540270289455143567902477749607666031055362627370280875632718258243332134011757058963228143142532958984375 : Int) * (522538589730025882927891478755028514939965888823529669194696714273889028338342878201041285054676936886335674016983576425691180989204580517018516836610736128 : Int) = (54319070976831182608029383537189420632540270289455143567902477749607666031055362627370280875632718258243332134011757058963228143142532958984375 : Int) * 1 * 1045077179460051765855782957510057029879931777647059338389393428547778056676685756402082570109353873772671348033967152851382361978409161034037033673221472256 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G022082F01LogY) * q11EdgeS004G022082F01LogP6) / ((1 : Rat) - (q11EdgeS004G022082F01LogY ^ 2)))) = N3.frac (54319070976831182608029383537189420632540270289455143567902477749607666031055362627370280875632718258243332134011757058963228143142532958984375) (522538589730025882927891478755028514939965888823529669194696714273889028338342878201041285054676936886335674016983576425691180989204580517018516836610736128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G022082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G022082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G022082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G022082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((908683796947 : Int) * 549755813888 - (454341898473 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G022082F01LogUp - q11EdgeS004G022082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (908683796946 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (454341898473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (908683796946 : Int) = (1 : Int) * 1099511627776 * (454341898473 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G022082F01LogUp - q11EdgeS004G022082F01LogDown) / q11EdgeS004G022082F01LogDown) = N3.frac (1) (908683796946) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (103554970304153595593460229330778577392206997476157151990523812934464654059948449568051072319700720177124365602239421907595751684992139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (522538589730025882927891478755028514939965888823529669194696714273889028338342878201041285054676936886335674016983576425691180989204580517018516836610736128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (17243773461090854136620418798915940993018874331176479083424991571038337935165314980634362406804338917249077242560458022047808972643751157061611055608154292224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-19740084399155345590052306698264509276515589849041090837355572929146387522932663367142534334122068408145743961076486856829559798556920 : Int) * 522538589730025882927891478755028514939965888823529669194696714273889028338342878201041285054676936886335674016983576425691180989204580517018516836610736128 - (54319070976831182608029383537189420632540270289455143567902477749607666031055362627370280875632718258243332134011757058963228143142532958984375 : Int) * 103554970304153595593460229330778577392206997476157151990523812934464654059948449568051072319700720177124365602239421907595751684992139) * (17243773461090854136620418798915940993018874331176479083424991571038337935165314980634362406804338917249077242560458022047808972643751157061611055608154292224 : Int) = (-3287080692334291257777545914512251028801522413039583055457906826774884930471313047635002944706894121197881065621979114670166449451373349579175255265456435095 : Int) * 103554970304153595593460229330778577392206997476157151990523812934464654059948449568051072319700720177124365602239421907595751684992139 * 522538589730025882927891478755028514939965888823529669194696714273889028338342878201041285054676936886335674016983576425691180989204580517018516836610736128 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082F01LogY) * q11EdgeS004G022082F01LogP6) / ((1 : Rat) - (q11EdgeS004G022082F01LogY ^ 2))))) = N3.frac (-3287080692334291257777545914512251028801522413039583055457906826774884930471313047635002944706894121197881065621979114670166449451373349579175255265456435095) (17243773461090854136620418798915940993018874331176479083424991571038337935165314980634362406804338917249077242560458022047808972643751157061611055608154292224) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G022082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (17243773461090854136620418798915940993018874331176479083424991571038337935165314980634362406804338917249077242560458022047808972643751157061611055608154292224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8222471933885027950582703971345873352536618390644301931107040200728577582914979448620969012643975695251978513031224261306671606370807245760732200435712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3287080692334291257777545914512251028801522413039583055457906826774884930471313047635002944706894121197881065621979114670166449451373349579175255265456435095 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 17243773461090854136620418798915940993018874331176479083424991571038337935165314980634362406804338917249077242560458022047808972643751157061611055608154292224) * (8222471933885027950582703971345873352536618390644301931107040200728577582914979448620969012643975695251978513031224261306671606370807245760732200435712000000000000000000000 : Int) = (21230130736705708542504430526997077167885135478361386526932131676285377197999404376612211912298756070664499975346817004902885114075985193058229648185094434645132973838127741 : Int) * 17243773461090854136620418798915940993018874331176479083424991571038337935165314980634362406804338917249077242560458022047808972643751157061611055608154292224 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082F01LogY) * q11EdgeS004G022082F01LogP6) / ((1 : Rat) - (q11EdgeS004G022082F01LogY ^ 2))))) + ((q11EdgeS004G022082F01LogK : Rat) * L2.lo)) = N3.frac (21230130736705708542504430526997077167885135478361386526932131676285377197999404376612211912298756070664499975346817004902885114075985193058229648185094434645132973838127741) (8222471933885027950582703971345873352536618390644301931107040200728577582914979448620969012643975695251978513031224261306671606370807245760732200435712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (103554970304153595593460229330778577392206997476157151990523812934464654059948449568051072319700720177124365602239421907595751684992139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (522538589730025882927891478755028514939965888823529669194696714273889028338342878201041285054676936886335674016983576425691180989204580517018516836610736128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (17243773461090854136620418798915940993018874331176479083424991571038337935165314980634362406804338917249077242560458022047808972643751157061611055608154292224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-19740084399155345590052306698264509276515589849041090837355572929146387522932663367142534334122068408145743961076486856829559798556920 : Int) * 522538589730025882927891478755028514939965888823529669194696714273889028338342878201041285054676936886335674016983576425691180989204580517018516836610736128 + (54319070976831182608029383537189420632540270289455143567902477749607666031055362627370280875632718258243332134011757058963228143142532958984375 : Int) * 103554970304153595593460229330778577392206997476157151990523812934464654059948449568051072319700720177124365602239421907595751684992139) * (17243773461090854136620418798915940993018874331176479083424991571038337935165314980634362406804338917249077242560458022047808972643751157061611055608154292224 : Int) = (-3287080692330706199093075056460121089488067911277835397618802787299403366939838941676953290773487682660089306216935054749321673485481776521727848090163466345 : Int) * 103554970304153595593460229330778577392206997476157151990523812934464654059948449568051072319700720177124365602239421907595751684992139 * 522538589730025882927891478755028514939965888823529669194696714273889028338342878201041285054676936886335674016983576425691180989204580517018516836610736128 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082F01LogY) * q11EdgeS004G022082F01LogP6) / ((1 : Rat) - (q11EdgeS004G022082F01LogY ^ 2))))) = N3.frac (-3287080692330706199093075056460121089488067911277835397618802787299403366939838941676953290773487682660089306216935054749321673485481776521727848090163466345) (17243773461090854136620418798915940993018874331176479083424991571038337935165314980634362406804338917249077242560458022047808972643751157061611055608154292224) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (17243773461090854136620418798915940993018874331176479083424991571038337935165314980634362406804338917249077242560458022047808972643751157061611055608154292224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (908683796946 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (17243773461090854136620418798915940993018874331176479083424991571038337935165314980634362406804338917249077242560458022047808972643751157061611055608154292224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3287080692330706199093075056460121089488067911277835397618802787299403366939838941676953290773487682660089306216935054749321673485481776521727848090163466345 : Int) * 908683796946 + (1 : Int) * 17243773461090854136620418798915940993018874331176479083424991571038337935165314980634362406804338917249077242560458022047808972643751157061611055608154292224) * (17243773461090854136620418798915940993018874331176479083424991571038337935165314980634362406804338917249077242560458022047808972643751157061611055608154292224 : Int) = (-3287080692311729550099172512842639643239434142483512879456778274977022520925428382510854849628285136225066567031083471705636738596732136522769847833221124201 : Int) * 17243773461090854136620418798915940993018874331176479083424991571038337935165314980634362406804338917249077242560458022047808972643751157061611055608154292224 * 908683796946 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082F01LogY) * q11EdgeS004G022082F01LogP6) / ((1 : Rat) - (q11EdgeS004G022082F01LogY ^ 2))))) + ((q11EdgeS004G022082F01LogUp - q11EdgeS004G022082F01LogDown) / q11EdgeS004G022082F01LogDown)) = N3.frac (-3287080692311729550099172512842639643239434142483512879456778274977022520925428382510854849628285136225066567031083471705636738596732136522769847833221124201) (17243773461090854136620418798915940993018874331176479083424991571038337935165314980634362406804338917249077242560458022047808972643751157061611055608154292224) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G022082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (17243773461090854136620418798915940993018874331176479083424991571038337935165314980634362406804338917249077242560458022047808972643751157061611055608154292224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8222471933885027950582703971345873352536618390644301931107040200728577582914979448620969012643975695251978513031224261306671606370807245760732200435712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3287080692311729550099172512842639643239434142483512879456778274977022520925428382510854849628285136225066567031083471705636738596732136522769847833221124201 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 17243773461090854136620418798915940993018874331176479083424991571038337935165314980634362406804338917249077242560458022047808972643751157061611055608154292224) * (8222471933885027950582703971345873352536618390644301931107040200728577582914979448620969012643975695251978513031224261306671606370807245760732200435712000000000000000000000 : Int) = (21230130736716466803110885612519716824957474510416160782671917847780132144650665053667714540062156265259527874239273535775957747735769054764294179188479175246790099417214339 : Int) * 17243773461090854136620418798915940993018874331176479083424991571038337935165314980634362406804338917249077242560458022047808972643751157061611055608154292224 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082F01LogY) * q11EdgeS004G022082F01LogP6) / ((1 : Rat) - (q11EdgeS004G022082F01LogY ^ 2))))) + ((q11EdgeS004G022082F01LogUp - q11EdgeS004G022082F01LogDown) / q11EdgeS004G022082F01LogDown)) + ((q11EdgeS004G022082F01LogK : Rat) * L2.hi)) = N3.frac (21230130736716466803110885612519716824957474510416160782671917847780132144650665053667714540062156265259527874239273535775957747735769054764294179188479175246790099417214339) (8222471933885027950582703971345873352536618390644301931107040200728577582914979448620969012643975695251978513031224261306671606370807245760732200435712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8222471933885027950582703971345873352536618390644301931107040200728577582914979448620969012643975695251978513031224261306671606370807245760732200435712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2838900003783 : Int) * 8222471933885027950582703971345873352536618390644301931107040200728577582914979448620969012643975695251978513031224261306671606370807245760732200435712000000000000000000000 ≤ (21230130736705708542504430526997077167885135478361386526932131676285377197999404376612211912298756070664499975346817004902885114075985193058229648185094434645132973838127741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 766496644175851122292845938024499361280401384292731643814600584934803949915479883354665193284194088113364980536780727182552879421241499024274928650108980731454839131734016 rfl
  have hInt115 : (21230130736705708542504430526997077167885135478361386526932131676285377197999404376612211912298756070664499975346817004902885114075985193058229648185094434645132973838127741 : Int) * 1099511627776 < ((2838900003783 : Int)+1) * 8222471933885027950582703971345873352536618390644301931107040200728577582914979448620969012643975695251978513031224261306671606370807245760732200435712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7455975289709176828289858033321373991256217006351570287292439615793773632999499565266303819359781607138613532494443534124118726949565746736457271785603019268545160868265983 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082F01LogY) * q11EdgeS004G022082F01LogP6) / ((1 : Rat) - (q11EdgeS004G022082F01LogY ^ 2))))) + ((q11EdgeS004G022082F01LogK : Rat) * L2.lo))) = N3.frac (2838900003783) 1099511627776 := root129_rdn_cert (2838900003783 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8222471933885027950582703971345873352536618390644301931107040200728577582914979448620969012643975695251978513031224261306671606370807245760732200435712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2838900003785 : Int)-1) * 8222471933885027950582703971345873352536618390644301931107040200728577582914979448620969012643975695251978513031224261306671606370807245760732200435712000000000000000000000 < (21230130736716466803110885612519716824957474510416160782671917847780132144650665053667714540062156265259527874239273535775957747735769054764294179188479175246790099417214339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4372857341732671187740963014576545727028866914319634219080662822961893598796049384715254336334500620239414295079646347824163245820719187693117432741940729222206829377880063 rfl
  have hInt119 : (21230130736716466803110885612519716824957474510416160782671917847780132144650665053667714540062156265259527874239273535775957747735769054764294179188479175246790099417214339 : Int) * 1099511627776 ≤ (2838900003785 : Int) * 8222471933885027950582703971345873352536618390644301931107040200728577582914979448620969012643975695251978513031224261306671606370807245760732200435712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3849614592152356762841740956769327625507751476324667712026377377766683984118930063905714676309475075012564217951577913482508360550088058067614767693771270777793170622119936 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082F01LogY) * q11EdgeS004G022082F01LogP6) / ((1 : Rat) - (q11EdgeS004G022082F01LogY ^ 2))))) + ((q11EdgeS004G022082F01LogUp - q11EdgeS004G022082F01LogDown) / q11EdgeS004G022082F01LogDown)) + ((q11EdgeS004G022082F01LogK : Rat) * L2.hi))) = N3.frac (2838900003785) 1099511627776 := root129_rup_cert (2838900003785 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G022082F01LogPositive.lo = N3.frac (2838900003783) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G022082F01LogPositive.hi = N3.frac (2838900003785) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2838900003783 : Int) * 1099511627776 = (2838900003783 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082F01LogY) * q11EdgeS004G022082F01LogP6) / ((1 : Rat) - (q11EdgeS004G022082F01LogY ^ 2))))) + ((q11EdgeS004G022082F01LogK : Rat) * L2.lo))) = q11EdgeS004G022082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2838900003785 : Int) * 1099511627776 = (2838900003785 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G022082F01LogY * q11EdgeS004G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082F01LogY) * q11EdgeS004G022082F01LogP6) / ((1 : Rat) - (q11EdgeS004G022082F01LogY ^ 2))))) + ((q11EdgeS004G022082F01LogUp - q11EdgeS004G022082F01LogDown) / q11EdgeS004G022082F01LogDown)) + ((q11EdgeS004G022082F01LogK : Rat) * L2.hi))) = q11EdgeS004G022082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G022082F01LogValue : QI := ⟨((2838900003783 : Rat) / 1099511627776), ((2838900003785 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G022082F01LogValue_exact : logI q11EdgeS004G022082F01LogArgument = q11EdgeS004G022082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G022082F01LogArgument q11EdgeS004G022082F01LogK q11EdgeS004G022082F01LogPositive q11EdgeS004G022082F01LogValue q11EdgeS004G022082F01LogK_exact q11EdgeS004G022082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F01LogArgument = N3.frac (446966299888494678614754166237567724444016361) (33801956577382884354898591649445684025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33801956577382884354898591649445684025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33801956577382884354898591649445684024999999 rfl
  have hInt7 : (0 : Int) * 33801956577382884354898591649445684025000000 < (446966299888494678614754166237567724444016361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 446966299888494678614754166237567724444016360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G022082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082F01LogPositive.lo = N3.frac (2838900003783) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G022082F01LogPositive.hi = N3.frac (2838900003785) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G022082F01LogValue.lo = N3.frac (2838900003783) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G022082F01LogValue.hi = N3.frac (2838900003785) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2838900003783 : Int) * 1099511627776 = (2838900003783 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G022082F01LogPositive.lo = q11EdgeS004G022082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2838900003785 : Int) * 1099511627776 = (2838900003785 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G022082F01LogPositive.hi = q11EdgeS004G022082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G022082F01AtanMagnitude : Rat := ((20630662974275002788269 : Rat) / 4619745136950000000000)
def q11EdgeS004G022082F01AtanReduced : Rat := ((4619745136950000000000 : Rat) / 20630662974275002788269)
def q11EdgeS004G022082F01AtanRatio : Rat := ((-2151682426475002788269 : Rat) / 87142397034050011153076)
def q11EdgeS004G022082F01AtanDown : Rat := ((-6787166545 : Rat) / 274877906944)
def q11EdgeS004G022082F01AtanUp : Rat := ((-27148666179 : Rat) / 1099511627776)
def q11EdgeS004G022082F01AtanIndex : Nat := 1
theorem q11EdgeS004G022082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G022082F01AtanArgument = q11EdgeS004G022082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G022082F01AtanArgument = N3.frac (20630662974275002788269) (4619745136950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt5 : (0 : Int) * 4619745136950000000000 ≤ (20630662974275002788269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20630662974275002788269 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G022082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G022082F01AtanMagnitude = N3.frac (20630662974275002788269) (4619745136950000000000) := rfl
  have hInt8 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20630662974275002788269 : Int) * 4619745136950000000000 = (20630662974275002788269 : Int) * 4619745136950000000000 := rfl
  have hBridge11 : q11EdgeS004G022082F01AtanArgument = q11EdgeS004G022082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G022082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G022082F01AtanMagnitude = q11EdgeS004G022082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G022082F01AtanMagnitude = N3.frac (20630662974275002788269) (4619745136950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt5 : (1 : Int) * 4619745136950000000000 < (20630662974275002788269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16010917837325002788268 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G022082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20630662974275002788269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20630662974275002788269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4619745136950000000000 * (20630662974275002788269 : Int) = (4619745136950000000000 : Int) * 1 * (20630662974275002788269 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G022082F01AtanMagnitude) = N3.frac (4619745136950000000000) (20630662974275002788269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G022082F01AtanReduced = N3.frac (4619745136950000000000) (20630662974275002788269) := rfl
  have hInt14 : (20630662974275002788269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (20630662974275002788269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4619745136950000000000 : Int) * 20630662974275002788269 = (4619745136950000000000 : Int) * 20630662974275002788269 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G022082F01AtanMagnitude) = q11EdgeS004G022082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G022082F01AtanIndex_exact : atIdx q11EdgeS004G022082F01AtanReduced = q11EdgeS004G022082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G022082F01AtanReduced = N3.frac (4619745136950000000000) (20630662974275002788269) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (20630662974275002788269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20630662974275002788268 rfl
  have hInt12 : (1 : Int) * 20630662974275002788269 ≤ (4619745136950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16327298121324997211731 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (20630662974275002788269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20630662974275002788268 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (4619745136950000000000 : Int) * 8 < (3 : Int) * 20630662974275002788269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24934027827225008364806 rfl
  have hBridge25 : q11EdgeS004G022082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G022082F01AtanIndex]
theorem q11EdgeS004G022082F01AtanRatio_exact : (q11EdgeS004G022082F01AtanReduced - (q11EdgeS004G022082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G022082F01AtanReduced * ((q11EdgeS004G022082F01AtanIndex : Rat) / 4)) = q11EdgeS004G022082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G022082F01AtanReduced = N3.frac (4619745136950000000000) (20630662974275002788269) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G022082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G022082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G022082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G022082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (20630662974275002788269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82522651897100011153076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4619745136950000000000 : Int) * 4 - (1 : Int) * 20630662974275002788269) * (82522651897100011153076 : Int) = (-2151682426475002788269 : Int) * 20630662974275002788269 * 4 := rfl
  have hBridge16 : (q11EdgeS004G022082F01AtanReduced - ((q11EdgeS004G022082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2151682426475002788269) (82522651897100011153076) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (20630662974275002788269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20630662974275002788269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4619745136950000000000 : Int) * (1 : Int) * (20630662974275002788269 : Int) = (1154936284237500000000 : Int) * 20630662974275002788269 * 4 := rfl
  have hBridge22 : (q11EdgeS004G022082F01AtanReduced * ((q11EdgeS004G022082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1154936284237500000000) (20630662974275002788269) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20630662974275002788269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20630662974275002788269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 20630662974275002788269 + (1154936284237500000000 : Int) * 1) * (20630662974275002788269 : Int) = (21785599258512502788269 : Int) * 1 * 20630662974275002788269 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G022082F01AtanReduced * ((q11EdgeS004G022082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (21785599258512502788269) (20630662974275002788269) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (82522651897100011153076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (20630662974275002788269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87142397034050011153076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21785599258512502788269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2151682426475002788269 : Int) * 20630662974275002788269 * (87142397034050011153076 : Int) = (-2151682426475002788269 : Int) * 82522651897100011153076 * (21785599258512502788269 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G022082F01AtanReduced - ((q11EdgeS004G022082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082F01AtanReduced * ((q11EdgeS004G022082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2151682426475002788269) (87142397034050011153076) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G022082F01AtanRatio = N3.frac (-2151682426475002788269) (87142397034050011153076) := rfl
  have hInt35 : (87142397034050011153076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (87142397034050011153076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2151682426475002788269 : Int) * 87142397034050011153076 = (-2151682426475002788269 : Int) * 87142397034050011153076 := rfl
  have hBridge38 : ((q11EdgeS004G022082F01AtanReduced - ((q11EdgeS004G022082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082F01AtanReduced * ((q11EdgeS004G022082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G022082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G022082F01AtanDown_exact : rdn q11EdgeS004G022082F01AtanRatio = q11EdgeS004G022082F01AtanDown := by
  have hBridge1 : q11EdgeS004G022082F01AtanRatio = N3.frac (-2151682426475002788269) (87142397034050011153076) := rfl
  have hInt2 : 0 < (87142397034050011153076 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-27148666180 : Int) * 87142397034050011153076 ≤ (-2151682426475002788269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11902092716350336809936 rfl
  have hInt4 : (-2151682426475002788269 : Int) * 1099511627776 < ((-27148666180 : Int)+1) * 87142397034050011153076 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75240304317699674343139 rfl
  have hBridge5 : (rdn q11EdgeS004G022082F01AtanRatio) = N3.frac (-27148666180) 1099511627776 := root129_rdn_cert (-27148666180 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082F01AtanDown = N3.frac (-6787166545) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-27148666180 : Int) * 274877906944 = (-6787166545 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G022082F01AtanRatio) = q11EdgeS004G022082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G022082F01AtanUp_exact : rup q11EdgeS004G022082F01AtanRatio = q11EdgeS004G022082F01AtanUp := by
  have hBridge1 : q11EdgeS004G022082F01AtanRatio = N3.frac (-2151682426475002788269) (87142397034050011153076) := rfl
  have hInt2 : 0 < (87142397034050011153076 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-27148666179 : Int)-1) * 87142397034050011153076 < (-2151682426475002788269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11902092716350336809935 rfl
  have hInt4 : (-2151682426475002788269 : Int) * 1099511627776 ≤ (-27148666179 : Int) * 87142397034050011153076 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75240304317699674343140 rfl
  have hBridge5 : (rup q11EdgeS004G022082F01AtanRatio) = N3.frac (-27148666179) 1099511627776 := root129_rup_cert (-27148666179 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082F01AtanUp = N3.frac (-27148666179) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-27148666179 : Int) * 1099511627776 = (-27148666179 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G022082F01AtanRatio) = q11EdgeS004G022082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G022082F01AtanH0 : Rat := ((1706252697368245536078199070636351892207564716662665108984101298371984902610755807355951205068910122056331866455796193 : Rat) / (693 * 2 ^ 380))
def q11EdgeS004G022082F01AtanH1 : Rat := ((7526132070182913710174677815117708640402027165427701430661741161867784842683682268811902736831 : Rat) / (693 * 2 ^ 304))
def q11EdgeS004G022082F01AtanH2 : Rat := ((298801771158152994906903177604391972788623317642798855386951842669732133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G022082F01AtanH3 : Rat := ((564922212216173885667683600416308750581992551679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G022082F01AtanH4 : Rat := ((830721910317671452477271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G022082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082F01AtanP1 : Rat := ((46065629709567237025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G022082F01AtanP2 : Rat := ((2122042240538963686183091309292530850625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G022082F01AtanP3 : Rat := ((97753212080728310681755619988739247243936491272554244390625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G022082F01AtanP4 : Rat := ((4503063270631625016103730119215375692954020186581584001313203734817386062890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G022082F01AtanP5 : Rat := ((207436445183669196749795446450496179255165799320306890995599095609266034888173620406168666025390625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G022082F01AtanP6 : Rat := ((9555690472099847343468103451431389031290881399384828088732492189887079831515371848996005760646807729094539277587890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G022082F01AtanH6_exact : hsum (-q11EdgeS004G022082F01AtanDown ^ 2) 6 0 = q11EdgeS004G022082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G022082F01AtanDown = N3.frac (-6787166545) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6787166545 : Int) * (-6787166545 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46065629709567237025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F01AtanDown ^ 2) = (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) := pow_two q11EdgeS004G022082F01AtanDown
  have hBridge8 : (q11EdgeS004G022082F01AtanDown ^ 2) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F01AtanDown ^ 2)) = N3.frac (-46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G022082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G022082F01AtanH5_exact : hsum (-q11EdgeS004G022082F01AtanDown ^ 2) 5 1 = q11EdgeS004G022082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G022082F01AtanDown = N3.frac (-6787166545) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6787166545 : Int) * (-6787166545 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46065629709567237025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F01AtanDown ^ 2) = (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) := pow_two q11EdgeS004G022082F01AtanDown
  have hBridge8 : (q11EdgeS004G022082F01AtanDown ^ 2) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F01AtanDown ^ 2)) = N3.frac (-46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-46065629709567237025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F01AtanDown ^ 2)) * q11EdgeS004G022082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082F01AtanDown ^ 2)) * q11EdgeS004G022082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082F01AtanDown ^ 2)) * q11EdgeS004G022082F01AtanH6)) = q11EdgeS004G022082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F01AtanDown ^ 2) 5 0 q11EdgeS004G022082F01AtanH6 q11EdgeS004G022082F01AtanH5 q11EdgeS004G022082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3a5dfdf29aa100fb : q11EdgeS004G022082F01AtanH4 = N3.frac (830721910317671452477271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G022082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F01AtanH4_exact : hsum (-q11EdgeS004G022082F01AtanDown ^ 2) 4 2 = q11EdgeS004G022082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G022082F01AtanDown = N3.frac (-6787166545) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6787166545 : Int) * (-6787166545 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46065629709567237025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F01AtanDown ^ 2) = (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) := pow_two q11EdgeS004G022082F01AtanDown
  have hBridge8 : (q11EdgeS004G022082F01AtanDown ^ 2) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F01AtanDown ^ 2)) = N3.frac (-46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F01AtanH4 = N3.frac (830721910317671452477271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3a5dfdf29aa100fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-46065629709567237025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-46065629709567237025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F01AtanDown ^ 2)) * q11EdgeS004G022082F01AtanH5) = N3.frac (-46065629709567237025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-46065629709567237025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830721910317671452477271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082F01AtanDown ^ 2)) * q11EdgeS004G022082F01AtanH5)) = N3.frac (830721910317671452477271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830721910317671452477271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830721910317671452477271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082F01AtanDown ^ 2)) * q11EdgeS004G022082F01AtanH5)) = q11EdgeS004G022082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F01AtanDown ^ 2) 4 1 q11EdgeS004G022082F01AtanH5 q11EdgeS004G022082F01AtanH4 q11EdgeS004G022082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2e2cbe81842d0029 : q11EdgeS004G022082F01AtanH3 = N3.frac (564922212216173885667683600416308750581992551679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G022082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F01AtanH3_exact : hsum (-q11EdgeS004G022082F01AtanDown ^ 2) 3 3 = q11EdgeS004G022082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G022082F01AtanDown = N3.frac (-6787166545) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6787166545 : Int) * (-6787166545 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46065629709567237025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F01AtanDown ^ 2) = (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) := pow_two q11EdgeS004G022082F01AtanDown
  have hBridge8 : (q11EdgeS004G022082F01AtanDown ^ 2) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F01AtanDown ^ 2)) = N3.frac (-46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F01AtanH3 = N3.frac (564922212216173885667683600416308750581992551679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2e2cbe81842d0029
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F01AtanH4 = N3.frac (830721910317671452477271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3a5dfdf29aa100fb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-46065629709567237025 : Int) * (830721910317671452477271 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-38267727912318175913949069384474775082158775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F01AtanDown ^ 2)) * q11EdgeS004G022082F01AtanH4) = N3.frac (-38267727912318175913949069384474775082158775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-38267727912318175913949069384474775082158775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564922212216173885667683600416308750581992551679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082F01AtanDown ^ 2)) * q11EdgeS004G022082F01AtanH4)) = N3.frac (564922212216173885667683600416308750581992551679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564922212216173885667683600416308750581992551679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564922212216173885667683600416308750581992551679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082F01AtanDown ^ 2)) * q11EdgeS004G022082F01AtanH4)) = q11EdgeS004G022082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F01AtanDown ^ 2) 3 2 q11EdgeS004G022082F01AtanH4 q11EdgeS004G022082F01AtanH3 q11EdgeS004G022082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6c5cb7b37e3867c9 : q11EdgeS004G022082F01AtanH2 = N3.frac (298801771158152994906903177604391972788623317642798855386951842669732133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G022082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F01AtanH2_exact : hsum (-q11EdgeS004G022082F01AtanDown ^ 2) 2 4 = q11EdgeS004G022082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G022082F01AtanDown = N3.frac (-6787166545) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6787166545 : Int) * (-6787166545 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46065629709567237025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F01AtanDown ^ 2) = (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) := pow_two q11EdgeS004G022082F01AtanDown
  have hBridge8 : (q11EdgeS004G022082F01AtanDown ^ 2) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F01AtanDown ^ 2)) = N3.frac (-46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F01AtanH2 = N3.frac (298801771158152994906903177604391972788623317642798855386951842669732133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6c5cb7b37e3867c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F01AtanH3 = N3.frac (564922212216173885667683600416308750581992551679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2e2cbe81842d0029
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-46065629709567237025 : Int) * (564922212216173885667683600416308750581992551679 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-26023497442659827272937136096338424133067942866202456704997554714975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F01AtanDown ^ 2)) * q11EdgeS004G022082F01AtanH3) = N3.frac (-26023497442659827272937136096338424133067942866202456704997554714975) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-26023497442659827272937136096338424133067942866202456704997554714975 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298801771158152994906903177604391972788623317642798855386951842669732133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082F01AtanDown ^ 2)) * q11EdgeS004G022082F01AtanH3)) = N3.frac (298801771158152994906903177604391972788623317642798855386951842669732133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298801771158152994906903177604391972788623317642798855386951842669732133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298801771158152994906903177604391972788623317642798855386951842669732133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082F01AtanDown ^ 2)) * q11EdgeS004G022082F01AtanH3)) = q11EdgeS004G022082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F01AtanDown ^ 2) 2 3 q11EdgeS004G022082F01AtanH3 q11EdgeS004G022082F01AtanH2 q11EdgeS004G022082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d90358956da5453d : q11EdgeS004G022082F01AtanH1 = N3.frac (7526132070182913710174677815117708640402027165427701430661741161867784842683682268811902736831) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G022082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F01AtanH1_exact : hsum (-q11EdgeS004G022082F01AtanDown ^ 2) 1 5 = q11EdgeS004G022082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G022082F01AtanDown = N3.frac (-6787166545) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6787166545 : Int) * (-6787166545 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46065629709567237025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F01AtanDown ^ 2) = (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) := pow_two q11EdgeS004G022082F01AtanDown
  have hBridge8 : (q11EdgeS004G022082F01AtanDown ^ 2) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F01AtanDown ^ 2)) = N3.frac (-46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F01AtanH1 = N3.frac (7526132070182913710174677815117708640402027165427701430661741161867784842683682268811902736831) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d90358956da5453d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F01AtanH2 = N3.frac (298801771158152994906903177604391972788623317642798855386951842669732133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6c5cb7b37e3867c9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-46065629709567237025 : Int) * (298801771158152994906903177604391972788623317642798855386951842669732133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-2752898349346864673497449243353042844200017561598951689433938946008441241610197241933964865 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F01AtanDown ^ 2)) * q11EdgeS004G022082F01AtanH2) = N3.frac (-2752898349346864673497449243353042844200017561598951689433938946008441241610197241933964865) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-2752898349346864673497449243353042844200017561598951689433938946008441241610197241933964865 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7526132070182913710174677815117708640402027165427701430661741161867784842683682268811902736831 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082F01AtanDown ^ 2)) * q11EdgeS004G022082F01AtanH2)) = N3.frac (7526132070182913710174677815117708640402027165427701430661741161867784842683682268811902736831) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7526132070182913710174677815117708640402027165427701430661741161867784842683682268811902736831 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7526132070182913710174677815117708640402027165427701430661741161867784842683682268811902736831 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082F01AtanDown ^ 2)) * q11EdgeS004G022082F01AtanH2)) = q11EdgeS004G022082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F01AtanDown ^ 2) 1 4 q11EdgeS004G022082F01AtanH2 q11EdgeS004G022082F01AtanH1 q11EdgeS004G022082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6a8e10b264d4f5f0 : q11EdgeS004G022082F01AtanH0 = N3.frac (1706252697368245536078199070636351892207564716662665108984101298371984902610755807355951205068910122056331866455796193) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G022082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F01AtanH0_exact : hsum (-q11EdgeS004G022082F01AtanDown ^ 2) 0 6 = q11EdgeS004G022082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G022082F01AtanDown = N3.frac (-6787166545) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6787166545 : Int) * (-6787166545 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46065629709567237025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F01AtanDown ^ 2) = (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) := pow_two q11EdgeS004G022082F01AtanDown
  have hBridge8 : (q11EdgeS004G022082F01AtanDown ^ 2) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F01AtanDown ^ 2)) = N3.frac (-46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F01AtanH0 = N3.frac (1706252697368245536078199070636351892207564716662665108984101298371984902610755807355951205068910122056331866455796193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6a8e10b264d4f5f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F01AtanH1 = N3.frac (7526132070182913710174677815117708640402027165427701430661741161867784842683682268811902736831) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d90358956da5453d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-46065629709567237025 : Int) * (7526132070182913710174677815117708640402027165427701430661741161867784842683682268811902736831 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-346696013090344803636853701118380724951490489369549821409159699407921617217127250929202095792786636105208374367775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F01AtanDown ^ 2)) * q11EdgeS004G022082F01AtanH1) = N3.frac (-346696013090344803636853701118380724951490489369549821409159699407921617217127250929202095792786636105208374367775) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-346696013090344803636853701118380724951490489369549821409159699407921617217127250929202095792786636105208374367775 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1706252697368245536078199070636351892207564716662665108984101298371984902610755807355951205068910122056331866455796193 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082F01AtanDown ^ 2)) * q11EdgeS004G022082F01AtanH1)) = N3.frac (1706252697368245536078199070636351892207564716662665108984101298371984902610755807355951205068910122056331866455796193) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1706252697368245536078199070636351892207564716662665108984101298371984902610755807355951205068910122056331866455796193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1706252697368245536078199070636351892207564716662665108984101298371984902610755807355951205068910122056331866455796193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082F01AtanDown ^ 2)) * q11EdgeS004G022082F01AtanH1)) = q11EdgeS004G022082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F01AtanDown ^ 2) 0 5 q11EdgeS004G022082F01AtanH1 q11EdgeS004G022082F01AtanH0 q11EdgeS004G022082F01AtanH1_exact hBridge33
theorem q11EdgeS004G022082F01AtanP0_exact : (q11EdgeS004G022082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G022082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G022082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1cc4247dc8f23435 : q11EdgeS004G022082F01AtanP1 = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G022082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F01AtanP1_exact : (q11EdgeS004G022082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G022082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G022082F01AtanP1 = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1cc4247dc8f23435
  have hBridge2 : q11EdgeS004G022082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082F01AtanDown = N3.frac (-6787166545) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6787166545 : Int) * (-6787166545 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46065629709567237025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F01AtanDown ^ 2) = (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) := pow_two q11EdgeS004G022082F01AtanDown
  have hBridge10 : (q11EdgeS004G022082F01AtanDown ^ 2) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (46065629709567237025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46065629709567237025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F01AtanP0 * (q11EdgeS004G022082F01AtanDown ^ 2)) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46065629709567237025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (46065629709567237025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F01AtanP0 * (q11EdgeS004G022082F01AtanDown ^ 2)) = q11EdgeS004G022082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F01AtanDown ^ 2) 0 q11EdgeS004G022082F01AtanP0 q11EdgeS004G022082F01AtanP1 q11EdgeS004G022082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c3e7af1b6ea234ae : q11EdgeS004G022082F01AtanP2 = N3.frac (2122042240538963686183091309292530850625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G022082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F01AtanP2_exact : (q11EdgeS004G022082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G022082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G022082F01AtanP2 = N3.frac (2122042240538963686183091309292530850625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c3e7af1b6ea234ae
  have hBridge2 : q11EdgeS004G022082F01AtanP1 = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1cc4247dc8f23435
  have hBridge3 : q11EdgeS004G022082F01AtanDown = N3.frac (-6787166545) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6787166545 : Int) * (-6787166545 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46065629709567237025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F01AtanDown ^ 2) = (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) := pow_two q11EdgeS004G022082F01AtanDown
  have hBridge10 : (q11EdgeS004G022082F01AtanDown ^ 2) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46065629709567237025 : Int) * (46065629709567237025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (2122042240538963686183091309292530850625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F01AtanP1 * (q11EdgeS004G022082F01AtanDown ^ 2)) = N3.frac (2122042240538963686183091309292530850625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2122042240538963686183091309292530850625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (2122042240538963686183091309292530850625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F01AtanP1 * (q11EdgeS004G022082F01AtanDown ^ 2)) = q11EdgeS004G022082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F01AtanDown ^ 2) 1 q11EdgeS004G022082F01AtanP1 q11EdgeS004G022082F01AtanP2 q11EdgeS004G022082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fd25a7b12edfa01d : q11EdgeS004G022082F01AtanP3 = N3.frac (97753212080728310681755619988739247243936491272554244390625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G022082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F01AtanP3_exact : (q11EdgeS004G022082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G022082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G022082F01AtanP3 = N3.frac (97753212080728310681755619988739247243936491272554244390625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fd25a7b12edfa01d
  have hBridge2 : q11EdgeS004G022082F01AtanP2 = N3.frac (2122042240538963686183091309292530850625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c3e7af1b6ea234ae
  have hBridge3 : q11EdgeS004G022082F01AtanDown = N3.frac (-6787166545) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6787166545 : Int) * (-6787166545 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46065629709567237025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F01AtanDown ^ 2) = (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) := pow_two q11EdgeS004G022082F01AtanDown
  have hBridge10 : (q11EdgeS004G022082F01AtanDown ^ 2) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2122042240538963686183091309292530850625 : Int) * (46065629709567237025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (97753212080728310681755619988739247243936491272554244390625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F01AtanP2 * (q11EdgeS004G022082F01AtanDown ^ 2)) = N3.frac (97753212080728310681755619988739247243936491272554244390625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97753212080728310681755619988739247243936491272554244390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (97753212080728310681755619988739247243936491272554244390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F01AtanP2 * (q11EdgeS004G022082F01AtanDown ^ 2)) = q11EdgeS004G022082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F01AtanDown ^ 2) 2 q11EdgeS004G022082F01AtanP2 q11EdgeS004G022082F01AtanP3 q11EdgeS004G022082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ef7b4a0d90753314 : q11EdgeS004G022082F01AtanP4 = N3.frac (4503063270631625016103730119215375692954020186581584001313203734817386062890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G022082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F01AtanP4_exact : (q11EdgeS004G022082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G022082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G022082F01AtanP4 = N3.frac (4503063270631625016103730119215375692954020186581584001313203734817386062890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ef7b4a0d90753314
  have hBridge2 : q11EdgeS004G022082F01AtanP3 = N3.frac (97753212080728310681755619988739247243936491272554244390625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fd25a7b12edfa01d
  have hBridge3 : q11EdgeS004G022082F01AtanDown = N3.frac (-6787166545) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6787166545 : Int) * (-6787166545 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46065629709567237025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F01AtanDown ^ 2) = (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) := pow_two q11EdgeS004G022082F01AtanDown
  have hBridge10 : (q11EdgeS004G022082F01AtanDown ^ 2) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97753212080728310681755619988739247243936491272554244390625 : Int) * (46065629709567237025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (4503063270631625016103730119215375692954020186581584001313203734817386062890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F01AtanP3 * (q11EdgeS004G022082F01AtanDown ^ 2)) = N3.frac (4503063270631625016103730119215375692954020186581584001313203734817386062890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4503063270631625016103730119215375692954020186581584001313203734817386062890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (4503063270631625016103730119215375692954020186581584001313203734817386062890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F01AtanP3 * (q11EdgeS004G022082F01AtanDown ^ 2)) = q11EdgeS004G022082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F01AtanDown ^ 2) 3 q11EdgeS004G022082F01AtanP3 q11EdgeS004G022082F01AtanP4 q11EdgeS004G022082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1483088c83e92b64 : q11EdgeS004G022082F01AtanP5 = N3.frac (207436445183669196749795446450496179255165799320306890995599095609266034888173620406168666025390625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G022082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F01AtanP5_exact : (q11EdgeS004G022082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G022082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G022082F01AtanP5 = N3.frac (207436445183669196749795446450496179255165799320306890995599095609266034888173620406168666025390625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1483088c83e92b64
  have hBridge2 : q11EdgeS004G022082F01AtanP4 = N3.frac (4503063270631625016103730119215375692954020186581584001313203734817386062890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ef7b4a0d90753314
  have hBridge3 : q11EdgeS004G022082F01AtanDown = N3.frac (-6787166545) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6787166545 : Int) * (-6787166545 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46065629709567237025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F01AtanDown ^ 2) = (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) := pow_two q11EdgeS004G022082F01AtanDown
  have hBridge10 : (q11EdgeS004G022082F01AtanDown ^ 2) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4503063270631625016103730119215375692954020186581584001313203734817386062890625 : Int) * (46065629709567237025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (207436445183669196749795446450496179255165799320306890995599095609266034888173620406168666025390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F01AtanP4 * (q11EdgeS004G022082F01AtanDown ^ 2)) = N3.frac (207436445183669196749795446450496179255165799320306890995599095609266034888173620406168666025390625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (207436445183669196749795446450496179255165799320306890995599095609266034888173620406168666025390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (207436445183669196749795446450496179255165799320306890995599095609266034888173620406168666025390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F01AtanP4 * (q11EdgeS004G022082F01AtanDown ^ 2)) = q11EdgeS004G022082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F01AtanDown ^ 2) 4 q11EdgeS004G022082F01AtanP4 q11EdgeS004G022082F01AtanP5 q11EdgeS004G022082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a1221cdb1e68ab29 : q11EdgeS004G022082F01AtanP6 = N3.frac (9555690472099847343468103451431389031290881399384828088732492189887079831515371848996005760646807729094539277587890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G022082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F01AtanP6_exact : (q11EdgeS004G022082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G022082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G022082F01AtanP6 = N3.frac (9555690472099847343468103451431389031290881399384828088732492189887079831515371848996005760646807729094539277587890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a1221cdb1e68ab29
  have hBridge2 : q11EdgeS004G022082F01AtanP5 = N3.frac (207436445183669196749795446450496179255165799320306890995599095609266034888173620406168666025390625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1483088c83e92b64
  have hBridge3 : q11EdgeS004G022082F01AtanDown = N3.frac (-6787166545) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6787166545 : Int) * (-6787166545 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46065629709567237025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F01AtanDown ^ 2) = (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanDown) := pow_two q11EdgeS004G022082F01AtanDown
  have hBridge10 : (q11EdgeS004G022082F01AtanDown ^ 2) = N3.frac (46065629709567237025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (207436445183669196749795446450496179255165799320306890995599095609266034888173620406168666025390625 : Int) * (46065629709567237025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (9555690472099847343468103451431389031290881399384828088732492189887079831515371848996005760646807729094539277587890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F01AtanP5 * (q11EdgeS004G022082F01AtanDown ^ 2)) = N3.frac (9555690472099847343468103451431389031290881399384828088732492189887079831515371848996005760646807729094539277587890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9555690472099847343468103451431389031290881399384828088732492189887079831515371848996005760646807729094539277587890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (9555690472099847343468103451431389031290881399384828088732492189887079831515371848996005760646807729094539277587890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F01AtanP5 * (q11EdgeS004G022082F01AtanDown ^ 2)) = q11EdgeS004G022082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F01AtanDown ^ 2) 5 q11EdgeS004G022082F01AtanP5 q11EdgeS004G022082F01AtanP6 q11EdgeS004G022082F01AtanP5_exact hBridge19
def q11EdgeS004G022082F01AtanSeries : QI := ⟨((-11375091004835404023024305731097851827142346419630724457832749829007417098236531590890164261238335092656543031978880179059234211596289052127616207059205 : Rat) / (9009 * 2 ^ 494)), ((-11375091004416326258634951389688841586337689660507305676442563135323666665698547165757187669672168520705301782159835010103358061932015668286688954255099 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS004G022082F01AtanShifted : QI := ⟨((48402019355561838246002011986323309660461472645445813562947189222362249697777771639116626854437278369516876983527974989691748599272672532578846130031760489478756059191 : Rat) / (4295825958251953125 * 2 ^ 494)), ((48402019355761670096678985372605406013823941160345264725863696084863781306622625182449342489467652946672334424380699243202586972673866404116169580387786088511656343497 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G022082F01AtanPositive : QI := ⟨((296729332867105594203503008884746327088519034186874538575944278591516035734904134272286859686445909701127467789494551191825328497028200008557777217141299549765351589943 : Rat) / (4295825958251953125 * 2 ^ 494)), ((296729332867305426055278569485473609926745440570649248928254891730082751917893134106606488368157036952957293889819892600343154402557235765472643277376024686389047506889 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G022082F01AtanValue : QI := ⟨((1484895088435 : Rat) / 1099511627776), ((1484895088437 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_522528980b6805e6 : q11EdgeS004G022082F01AtanSeries.lo = N3.frac (-11375091004835404023024305731097851827142346419630724457832749829007417098236531590890164261238335092656543031978880179059234211596289052127616207059205) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G022082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aba8bdc3e3c32c32 : q11EdgeS004G022082F01AtanSeries.hi = N3.frac (-11375091004416326258634951389688841586337689660507305676442563135323666665698547165757187669672168520705301782159835010103358061932015668286688954255099) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G022082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F01AtanSeries_exact : atser q11EdgeS004G022082F01AtanRatio = q11EdgeS004G022082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G022082F01AtanRatio q11EdgeS004G022082F01AtanDown q11EdgeS004G022082F01AtanUp q11EdgeS004G022082F01AtanH0 q11EdgeS004G022082F01AtanP6 q11EdgeS004G022082F01AtanSeries
    q11EdgeS004G022082F01AtanDown_exact q11EdgeS004G022082F01AtanUp_exact q11EdgeS004G022082F01AtanH0_exact q11EdgeS004G022082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F01AtanDown = N3.frac (-6787166545) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G022082F01AtanUp = N3.frac (-27148666179) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G022082F01AtanH0 = N3.frac (1706252697368245536078199070636351892207564716662665108984101298371984902610755807355951205068910122056331866455796193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6a8e10b264d4f5f0
  have hBridge7 : q11EdgeS004G022082F01AtanP6 = N3.frac (9555690472099847343468103451431389031290881399384828088732492189887079831515371848996005760646807729094539277587890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a1221cdb1e68ab29
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-6787166545 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6787166544 rfl
  have hBridge11 : q11EdgeS004G022082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-6787166545 : Int) * (1706252697368245536078199070636351892207564716662665108984101298371984902610755807355951205068910122056331866455796193 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (-11580621224893765647815543236073139423638629440855244678235671269201398896244804972850776925696141200032602249426187642467963185 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanH0) = N3.frac (-11580621224893765647815543236073139423638629440855244678235671269201398896244804972850776925696141200032602249426187642467963185) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G022082F01AtanDown) = N3.frac (6787166545) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-6787166545) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (6787166545 : Int) * (9555690472099847343468103451431389031290881399384828088732492189887079831515371848996005760646807729094539277587890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (64856062686611339789193836020154155996057428397467488784421462445675375560205368466740482137289290979957880127032999547119140625 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G022082F01AtanDown) * q11EdgeS004G022082F01AtanP6) = N3.frac (64856062686611339789193836020154155996057428397467488784421462445675375560205368466740482137289290979957880127032999547119140625) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (64856062686611339789193836020154155996057428397467488784421462445675375560205368466740482137289290979957880127032999547119140625 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (64856062686611339789193836020154155996057428397467488784421462445675375560205368466740482137289290979957880127032999547119140625 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G022082F01AtanDown) * q11EdgeS004G022082F01AtanP6) / (13 : Rat)) = N3.frac (64856062686611339789193836020154155996057428397467488784421462445675375560205368466740482137289290979957880127032999547119140625) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-11580621224893765647815543236073139423638629440855244678235671269201398896244804972850776925696141200032602249426187642467963185 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (64856062686611339789193836020154155996057428397467488784421462445675375560205368466740482137289290979957880127032999547119140625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (-11375091004835404023024305731097851827142346419630724457832749829007417098236531590890164261238335092656543031978880179059234211596289052127616207059205 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanH0) - (((-q11EdgeS004G022082F01AtanDown) * q11EdgeS004G022082F01AtanP6) / (13 : Rat))) = N3.frac (-11375091004835404023024305731097851827142346419630724457832749829007417098236531590890164261238335092656543031978880179059234211596289052127616207059205) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-11580621224893765647815543236073139423638629440855244678235671269201398896244804972850776925696141200032602249426187642467963185 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (64856062686611339789193836020154155996057428397467488784421462445675375560205368466740482137289290979957880127032999547119140625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (-11375091004835404022934415228214208510194523762906790797622214233248527158781323443940458190711890451961640723736597221761012589740221314755309078152955 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanH0) + (((-q11EdgeS004G022082F01AtanDown) * q11EdgeS004G022082F01AtanP6) / (13 : Rat))) = N3.frac (-11375091004835404022934415228214208510194523762906790797622214233248527158781323443940458190711890451961640723736597221761012589740221314755309078152955) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-27148666179 : Int) * 274877906944 - (-6787166545 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G022082F01AtanUp - q11EdgeS004G022082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-11375091004835404022934415228214208510194523762906790797622214233248527158781323443940458190711890451961640723736597221761012589740221314755309078152955 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (-11375091004416326258634951389688841586337689660507305676442563135323666665698547165757187669672168520705301782159835010103358061932015668286688954255099 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanH0) + (((-q11EdgeS004G022082F01AtanDown) * q11EdgeS004G022082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G022082F01AtanUp - q11EdgeS004G022082F01AtanDown)) = N3.frac (-11375091004416326258634951389688841586337689660507305676442563135323666665698547165757187669672168520705301782159835010103358061932015668286688954255099) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G022082F01AtanSeries.lo = N3.frac (-11375091004835404023024305731097851827142346419630724457832749829007417098236531590890164261238335092656543031978880179059234211596289052127616207059205) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_522528980b6805e6
  have hBridge53 : q11EdgeS004G022082F01AtanSeries.hi = N3.frac (-11375091004416326258634951389688841586337689660507305676442563135323666665698547165757187669672168520705301782159835010103358061932015668286688954255099) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_aba8bdc3e3c32c32
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-11375091004835404023024305731097851827142346419630724457832749829007417098236531590890164261238335092656543031978880179059234211596289052127616207059205 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (-11375091004835404023024305731097851827142346419630724457832749829007417098236531590890164261238335092656543031978880179059234211596289052127616207059205 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanH0) - (((-q11EdgeS004G022082F01AtanDown) * q11EdgeS004G022082F01AtanP6) / (13 : Rat))) = q11EdgeS004G022082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-11375091004416326258634951389688841586337689660507305676442563135323666665698547165757187669672168520705301782159835010103358061932015668286688954255099 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (-11375091004416326258634951389688841586337689660507305676442563135323666665698547165757187669672168520705301782159835010103358061932015668286688954255099 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G022082F01AtanDown * q11EdgeS004G022082F01AtanH0) + (((-q11EdgeS004G022082F01AtanDown) * q11EdgeS004G022082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G022082F01AtanUp - q11EdgeS004G022082F01AtanDown)) = q11EdgeS004G022082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_48e0532f22fa8d56 : q11EdgeS004G022082F01AtanShifted.lo = N3.frac (48402019355561838246002011986323309660461472645445813562947189222362249697777771639116626854437278369516876983527974989691748599272672532578846130031760489478756059191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G022082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4b7152406c12710b : q11EdgeS004G022082F01AtanShifted.hi = N3.frac (48402019355761670096678985372605406013823941160345264725863696084863781306622625182449342489467652946672334424380699243202586972673866404116169580387786088511656343497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G022082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F01AtanShifted_exact : atanS q11EdgeS004G022082F01AtanReduced = q11EdgeS004G022082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G022082F01AtanReduced q11EdgeS004G022082F01AtanRatio q11EdgeS004G022082F01AtanIndex q11EdgeS004G022082F01AtanSeries q11EdgeS004G022082F01AtanShifted
    q11EdgeS004G022082F01AtanIndex_exact q11EdgeS004G022082F01AtanRatio_exact q11EdgeS004G022082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G022082F01AtanSeries.lo = N3.frac (-11375091004835404023024305731097851827142346419630724457832749829007417098236531590890164261238335092656543031978880179059234211596289052127616207059205) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_522528980b6805e6
  have hBridge9 : q11EdgeS004G022082F01AtanSeries.hi = N3.frac (-11375091004416326258634951389688841586337689660507305676442563135323666665698547165757187669672168520705301782159835010103358061932015668286688954255099) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_aba8bdc3e3c32c32
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (-11375091004835404023024305731097851827142346419630724457832749829007417098236531590890164261238335092656543031978880179059234211596289052127616207059205 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (48402019355561838246002011986323309660461472645445813562947189222362249697777771639116626854437278369516876983527974989691748599272672532578846130031760489478756059191 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G022082F01AtanSeries.lo) = N3.frac (48402019355561838246002011986323309660461472645445813562947189222362249697777771639116626854437278369516876983527974989691748599272672532578846130031760489478756059191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (-11375091004416326258634951389688841586337689660507305676442563135323666665698547165757187669672168520705301782159835010103358061932015668286688954255099 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (48402019355761670096678985372605406013823941160345264725863696084863781306622625182449342489467652946672334424380699243202586972673866404116169580387786088511656343497 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G022082F01AtanSeries.hi) = N3.frac (48402019355761670096678985372605406013823941160345264725863696084863781306622625182449342489467652946672334424380699243202586972673866404116169580387786088511656343497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G022082F01AtanShifted.lo = N3.frac (48402019355561838246002011986323309660461472645445813562947189222362249697777771639116626854437278369516876983527974989691748599272672532578846130031760489478756059191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_48e0532f22fa8d56
  have hBridge21 : q11EdgeS004G022082F01AtanShifted.hi = N3.frac (48402019355761670096678985372605406013823941160345264725863696084863781306622625182449342489467652946672334424380699243202586972673866404116169580387786088511656343497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4b7152406c12710b
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (48402019355561838246002011986323309660461472645445813562947189222362249697777771639116626854437278369516876983527974989691748599272672532578846130031760489478756059191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (48402019355561838246002011986323309660461472645445813562947189222362249697777771639116626854437278369516876983527974989691748599272672532578846130031760489478756059191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G022082F01AtanSeries.lo) = q11EdgeS004G022082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (48402019355761670096678985372605406013823941160345264725863696084863781306622625182449342489467652946672334424380699243202586972673866404116169580387786088511656343497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (48402019355761670096678985372605406013823941160345264725863696084863781306622625182449342489467652946672334424380699243202586972673866404116169580387786088511656343497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G022082F01AtanSeries.hi) = q11EdgeS004G022082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G022082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cad70529d91fefa2 : q11EdgeS004G022082F01AtanPositive.lo = N3.frac (296729332867105594203503008884746327088519034186874538575944278591516035734904134272286859686445909701127467789494551191825328497028200008557777217141299549765351589943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G022082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_59ee7f8a2ee2371c : q11EdgeS004G022082F01AtanPositive.hi = N3.frac (296729332867305426055278569485473609926745440570649248928254891730082751917893134106606488368157036952957293889819892600343154402557235765472643277376024686389047506889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G022082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F01AtanPositive_exact : atanP q11EdgeS004G022082F01AtanMagnitude = q11EdgeS004G022082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G022082F01AtanMagnitude q11EdgeS004G022082F01AtanReduced q11EdgeS004G022082F01AtanShifted q11EdgeS004G022082F01AtanPositive
    q11EdgeS004G022082F01AtanReduced_exact q11EdgeS004G022082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F01AtanMagnitude = N3.frac (20630662974275002788269) (4619745136950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt7 : (1 : Int) * 4619745136950000000000 < (20630662974275002788269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16010917837325002788268 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G022082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G022082F01AtanShifted.lo = N3.frac (48402019355561838246002011986323309660461472645445813562947189222362249697777771639116626854437278369516876983527974989691748599272672532578846130031760489478756059191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_48e0532f22fa8d56
  have hBridge24 : q11EdgeS004G022082F01AtanShifted.hi = N3.frac (48402019355761670096678985372605406013823941160345264725863696084863781306622625182449342489467652946672334424380699243202586972673866404116169580387786088511656343497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4b7152406c12710b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (48402019355761670096678985372605406013823941160345264725863696084863781306622625182449342489467652946672334424380699243202586972673866404116169580387786088511656343497 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (296729332867105594203503008884746327088519034186874538575944278591516035734904134272286859686445909701127467789494551191825328497028200008557777217141299549765351589943 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082F01AtanShifted.hi) = N3.frac (296729332867105594203503008884746327088519034186874538575944278591516035734904134272286859686445909701127467789494551191825328497028200008557777217141299549765351589943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (48402019355561838246002011986323309660461472645445813562947189222362249697777771639116626854437278369516876983527974989691748599272672532578846130031760489478756059191 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (296729332867305426055278569485473609926745440570649248928254891730082751917893134106606488368157036952957293889819892600343154402557235765472643277376024686389047506889 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082F01AtanShifted.lo) = N3.frac (296729332867305426055278569485473609926745440570649248928254891730082751917893134106606488368157036952957293889819892600343154402557235765472643277376024686389047506889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G022082F01AtanPositive.lo = N3.frac (296729332867105594203503008884746327088519034186874538575944278591516035734904134272286859686445909701127467789494551191825328497028200008557777217141299549765351589943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cad70529d91fefa2
  have hBridge46 : q11EdgeS004G022082F01AtanPositive.hi = N3.frac (296729332867305426055278569485473609926745440570649248928254891730082751917893134106606488368157036952957293889819892600343154402557235765472643277376024686389047506889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_59ee7f8a2ee2371c
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (296729332867105594203503008884746327088519034186874538575944278591516035734904134272286859686445909701127467789494551191825328497028200008557777217141299549765351589943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (296729332867105594203503008884746327088519034186874538575944278591516035734904134272286859686445909701127467789494551191825328497028200008557777217141299549765351589943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082F01AtanShifted.hi) = q11EdgeS004G022082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (296729332867305426055278569485473609926745440570649248928254891730082751917893134106606488368157036952957293889819892600343154402557235765472643277376024686389047506889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (296729332867305426055278569485473609926745440570649248928254891730082751917893134106606488368157036952957293889819892600343154402557235765472643277376024686389047506889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082F01AtanShifted.lo) = q11EdgeS004G022082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G022082F01AtanValue_exact : atanI q11EdgeS004G022082F01AtanArgument = q11EdgeS004G022082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G022082F01AtanArgument q11EdgeS004G022082F01AtanMagnitude q11EdgeS004G022082F01AtanPositive q11EdgeS004G022082F01AtanValue
    q11EdgeS004G022082F01AtanMagnitude_exact q11EdgeS004G022082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F01AtanArgument = N3.frac (20630662974275002788269) (4619745136950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt7 : (0 : Int) * 4619745136950000000000 ≤ (20630662974275002788269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20630662974275002788269 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G022082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082F01AtanPositive.lo = N3.frac (296729332867105594203503008884746327088519034186874538575944278591516035734904134272286859686445909701127467789494551191825328497028200008557777217141299549765351589943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cad70529d91fefa2
  have hBridge10 : q11EdgeS004G022082F01AtanPositive.hi = N3.frac (296729332867305426055278569485473609926745440570649248928254891730082751917893134106606488368157036952957293889819892600343154402557235765472643277376024686389047506889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_59ee7f8a2ee2371c
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1484895088435 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (296729332867105594203503008884746327088519034186874538575944278591516035734904134272286859686445909701127467789494551191825328497028200008557777217141299549765351589943 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 168709987948541351006538870153315546849662073851414511913926658756723878442307212782604970664000859309326470529774348670944871249041203966483173678517645503177601056768 rfl
  have hInt13 : (296729332867105594203503008884746327088519034186874538575944278591516035734904134272286859686445909701127467789494551191825328497028200008557777217141299549765351589943 : Int) * 1099511627776 < ((1484895088435 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 51007454940495945966248703621736291029159181361622402914902599440658730893843322152268761230522571692071035895794028404563650726698703551675952849482354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS004G022082F01AtanPositive.lo) = N3.frac (1484895088435) 1099511627776 := root129_rdn_cert (1484895088435 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1484895088437 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (296729332867305426055278569485473609926745440570649248928254891730082751917893134106606488368157036952957293889819892600343154402557235765472643277376024686389047506889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 168709989686743045954338459290129068821850353370338291831199754492577958041125919143829764440762998423655379366577324496247652790473926190022746759581535917718963748863 rfl
  have hInt17 : (296729332867305426055278569485473609926745440570649248928254891730082751917893134106606488368157036952957293889819892600343154402557235765472643277376024686389047506889 : Int) * 1099511627776 ≤ (1484895088437 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 51007453202294251018449114484922769056970901842698622997629503704804651295024615791043967453760432577742127058991052579260869185265981328136379768418464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS004G022082F01AtanPositive.hi) = N3.frac (1484895088437) 1099511627776 := root129_rup_cert (1484895088437 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G022082F01AtanValue.lo = N3.frac (1484895088435) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G022082F01AtanValue.hi = N3.frac (1484895088437) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1484895088435 : Int) * 1099511627776 = (1484895088435 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G022082F01AtanPositive.lo) = q11EdgeS004G022082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1484895088437 : Int) * 1099511627776 = (1484895088437 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G022082F01AtanPositive.hi) = q11EdgeS004G022082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G022082F01 : EV := ⟨⟨((289398541133 : Rat) / 137438953472), ((1157594164535 : Rat) / 549755813888)⟩, ⟨((2838900003783 : Rat) / 2199023255552), ((2838900003785 : Rat) / 2199023255552)⟩, ⟨((1484895088435 : Rat) / 1099511627776), ((1484895088437 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G022082F01AtU_exact : edge q11EdgeS004G022082F01U q11EdgeS004G022082Y = q11EdgeS004G022082F01 := by
  refine q11Edge082_exact q11EdgeS004G022082F01U q11EdgeS004G022082Y q11EdgeS004G022082F01LogArgument q11EdgeS004G022082F01AtanArgument q11EdgeS004G022082F01LogValue q11EdgeS004G022082F01AtanValue q11EdgeS004G022082F01
    q11EdgeS004G022082F01LogArgument_exact q11EdgeS004G022082F01AtanArgument_exact q11EdgeS004G022082F01LogValue_exact q11EdgeS004G022082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F01U = N3.frac (20630662974275002788269) (5813945009834792405000) := rfl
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
  have hInt18 : (0 : Int) * 5813945009834792405000 ≤ (20630662974275002788269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20630662974275002788269 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G022082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1162789001966958481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1162789001966958480 rfl
  have hInt22 : (0 : Int) * 1162789001966958481 ≤ (923949027390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 923949027390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G022082F01LogValue.lo = N3.frac (2838900003783) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G022082F01LogValue.hi = N3.frac (2838900003785) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2838900003783 : Int) * (2199023255552 : Int) = (2838900003783 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F01LogValue.lo) = N3.frac (2838900003783) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2838900003785 : Int) * (2199023255552 : Int) = (2838900003785 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F01LogValue.hi) = N3.frac (2838900003785) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G022082F01AtanValue.lo = N3.frac (1484895088435) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G022082F01AtanValue.hi = N3.frac (1484895088437) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2838900003783 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (639876748231 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F01LogValue.lo) - (1 : Rat)) = N3.frac (639876748231) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12785000283127209852121183682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (20630662974275002788269 : Int) * (639876748231 : Int) * (12785000283127209852121183682560000 : Int) = (13201081537828779588906025913302139 : Int) * 5813945009834792405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F01LogValue.lo) - (1 : Rat))) = N3.frac (13201081537828779588906025913302139) (12785000283127209852121183682560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (923949027390000000 : Int) * (1484895088435 : Int) * (9988281471193132696969674752 : Int) = (10718495099497705369020703125 : Int) * 1162789001966958481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G022082Y * q11EdgeS004G022082F01AtanValue.lo) = N3.frac (10718495099497705369020703125) (9988281471193132696969674752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12785000283127209852121183682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12785000283127209852121183682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((13201081537828779588906025913302139 : Int) * 9988281471193132696969674752 + (10718495099497705369020703125 : Int) * 12785000283127209852121183682560000) * (12785000283127209852121183682560000 : Int) = (26920755265185842461252525913302139 : Int) * 12785000283127209852121183682560000 * 9988281471193132696969674752 := rfl
  have hBridge57 : ((q11EdgeS004G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F01AtanValue.lo)) = N3.frac (26920755265185842461252525913302139) (12785000283127209852121183682560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2838900003785 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (639876748233 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F01LogValue.hi) - (1 : Rat)) = N3.frac (639876748233) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12785000283127209852121183682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (20630662974275002788269 : Int) * (639876748233 : Int) * (12785000283127209852121183682560000 : Int) = (13201081537870040914854575918878677 : Int) * 5813945009834792405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F01LogValue.hi) - (1 : Rat))) = N3.frac (13201081537870040914854575918878677) (12785000283127209852121183682560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (923949027390000000 : Int) * (1484895088437 : Int) * (9988281471193132696969674752 : Int) = (10718495099512142072573671875 : Int) * 1162789001966958481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G022082Y * q11EdgeS004G022082F01AtanValue.hi) = N3.frac (10718495099512142072573671875) (9988281471193132696969674752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12785000283127209852121183682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12785000283127209852121183682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((13201081537870040914854575918878677 : Int) * 9988281471193132696969674752 + (10718495099512142072573671875 : Int) * 12785000283127209852121183682560000) * (12785000283127209852121183682560000 : Int) = (26920755265245582767748875918878677 : Int) * 12785000283127209852121183682560000 * 9988281471193132696969674752 := rfl
  have hBridge77 : ((q11EdgeS004G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F01AtanValue.hi)) = N3.frac (26920755265245582767748875918878677) (12785000283127209852121183682560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12785000283127209852121183682560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2315188329064 : Int) * 12785000283127209852121183682560000 ≤ (26920755265185842461252525913302139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7756297636741188662547305268772864 rfl
  have hInt80 : (26920755265185842461252525913302139 : Int) * 1099511627776 < ((2315188329064 : Int)+1) * 12785000283127209852121183682560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5028702646386021189573878413787135 rfl
  have hBridge81 : (rdn ((q11EdgeS004G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F01AtanValue.lo))) = N3.frac (2315188329064) 1099511627776 := root129_rdn_cert (2315188329064 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12785000283127209852121183682560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2315188329070 : Int)-1) * 12785000283127209852121183682560000 < (26920755265245582767748875918878677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9516457860744081436027360590692351 rfl
  have hInt84 : (26920755265245582767748875918878677 : Int) * 1099511627776 ≤ (2315188329070 : Int) * 12785000283127209852121183682560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3268542422383128416093823091867648 rfl
  have hBridge85 : (rup ((q11EdgeS004G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F01AtanValue.hi))) = N3.frac (2315188329070) 1099511627776 := root129_rup_cert (2315188329070 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G022082F01.g.lo = N3.frac (289398541133) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2315188329064 : Int) * 137438953472 = (289398541133 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F01AtanValue.lo))) = q11EdgeS004G022082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G022082F01.g.hi = N3.frac (1157594164535) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2315188329070 : Int) * 549755813888 = (1157594164535 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F01AtanValue.hi))) = q11EdgeS004G022082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G022082F01.l.lo = N3.frac (2838900003783) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2838900003783 : Int) * 2199023255552 = (2838900003783 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F01LogValue.lo) = q11EdgeS004G022082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G022082F01.l.hi = N3.frac (2838900003785) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2838900003785 : Int) * 2199023255552 = (2838900003785 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F01LogValue.hi) = q11EdgeS004G022082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G022082F01.a.lo = N3.frac (1484895088435) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1484895088435 : Int) * 1099511627776 = (1484895088435 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G022082F01AtanValue.lo = q11EdgeS004G022082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G022082F01.a.hi = N3.frac (1484895088437) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1484895088437 : Int) * 1099511627776 = (1484895088437 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G022082F01AtanValue.hi = q11EdgeS004G022082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G022082F01_exact : edge (q11EdgeS004G022082X + frequencyEdge 1) q11EdgeS004G022082Y = q11EdgeS004G022082F01 := by
  rw [q11EdgeS004G022082F01U_exact]
  exact q11EdgeS004G022082F01AtU_exact

end Li2Lean.P0.Q11Data
end
