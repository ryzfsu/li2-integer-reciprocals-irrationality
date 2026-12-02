/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G006.Coordinates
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
def q11EdgeS001G006082F01U : Rat := ((19540591986272207137261 : Rat) / 5006365377294567445000)
def q11EdgeS001G006082F01LogArgument : Rat := ((382001638549317807097485193906267828894582121 : Rat) / 25063694290973776644765473509653828025000000)
def q11EdgeS001G006082F01AtanArgument : Rat := ((19540591986272207137261 : Rat) / 408538095350000000000)
theorem q11EdgeS001G006082F01U_exact : q11EdgeS001G006082X + frequencyEdge 1 = q11EdgeS001G006082F01U := by
  have hBridge1 : q11EdgeS001G006082X = N3.frac (12031043920330355969761) (5006365377294567445000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031043920330355969761 : Int) * 2 + (3 : Int) * 5006365377294567445000) * (5006365377294567445000 : Int) = (19540591986272207137261 : Int) * 5006365377294567445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G006082X + frequencyEdge 1) = N3.frac (19540591986272207137261) (5006365377294567445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G006082F01U = N3.frac (19540591986272207137261) (5006365377294567445000) := rfl
  have hInt9 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19540591986272207137261 : Int) * 5006365377294567445000 = (19540591986272207137261 : Int) * 5006365377294567445000 := rfl
  have hBridge12 : (q11EdgeS001G006082X + frequencyEdge 1) = q11EdgeS001G006082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G006082F01LogArgument_exact : q11EdgeS001G006082F01U ^ 2 + q11EdgeS001G006082Y ^ 2 = q11EdgeS001G006082F01LogArgument := by
  have hBridge1 : q11EdgeS001G006082F01U = N3.frac (19540591986272207137261) (5006365377294567445000) := rfl
  have hInt2 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19540591986272207137261 : Int) * (19540591986272207137261 : Int) * (25063694290973776644765473509653828025000000 : Int) = (381834735173965601405862693906267828894582121 : Int) * 5006365377294567445000 * 5006365377294567445000 := rfl
  have hBridge6 : (q11EdgeS001G006082F01U * q11EdgeS001G006082F01U) = N3.frac (381834735173965601405862693906267828894582121) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F01U ^ 2) = (q11EdgeS001G006082F01U * q11EdgeS001G006082F01U) := pow_two q11EdgeS001G006082F01U
  have hBridge8 : (q11EdgeS001G006082F01U ^ 2) = N3.frac (381834735173965601405862693906267828894582121) (25063694290973776644765473509653828025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt10 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81707619070000000 : Int) * (81707619070000000 : Int) * (1002547771638951065790618940386153121 : Int) = (6676135014088227664900000000000000 : Int) * 1001273075458913489 * 1001273075458913489 := rfl
  have hBridge14 : (q11EdgeS001G006082Y * q11EdgeS001G006082Y) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G006082Y ^ 2) = (q11EdgeS001G006082Y * q11EdgeS001G006082Y) := pow_two q11EdgeS001G006082Y
  have hBridge16 : (q11EdgeS001G006082Y ^ 2) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := hBridge15.trans hBridge14
  have hInt17 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((381834735173965601405862693906267828894582121 : Int) * 1002547771638951065790618940386153121 + (6676135014088227664900000000000000 : Int) * 25063694290973776644765473509653828025000000) * (25063694290973776644765473509653828025000000 : Int) = (382001638549317807097485193906267828894582121 : Int) * 25063694290973776644765473509653828025000000 * 1002547771638951065790618940386153121 := rfl
  have hBridge21 : ((q11EdgeS001G006082F01U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = N3.frac (382001638549317807097485193906267828894582121) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G006082F01LogArgument = N3.frac (382001638549317807097485193906267828894582121) (25063694290973776644765473509653828025000000) := rfl
  have hInt23 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (382001638549317807097485193906267828894582121 : Int) * 25063694290973776644765473509653828025000000 = (382001638549317807097485193906267828894582121 : Int) * 25063694290973776644765473509653828025000000 := rfl
  have hBridge26 : ((q11EdgeS001G006082F01U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = q11EdgeS001G006082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G006082F01AtanArgument_exact : q11EdgeS001G006082F01U / q11EdgeS001G006082Y = q11EdgeS001G006082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G006082F01U = N3.frac (19540591986272207137261) (5006365377294567445000) := rfl
  have hBridge2 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81707619070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19540591986272207137261 : Int) * 1001273075458913489 * (408538095350000000000 : Int) = (19540591986272207137261 : Int) * 5006365377294567445000 * (81707619070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G006082F01U / q11EdgeS001G006082Y) = N3.frac (19540591986272207137261) (408538095350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G006082F01AtanArgument = N3.frac (19540591986272207137261) (408538095350000000000) := rfl
  have hInt10 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19540591986272207137261 : Int) * 408538095350000000000 = (19540591986272207137261 : Int) * 408538095350000000000 := rfl
  have hBridge13 : (q11EdgeS001G006082F01U / q11EdgeS001G006082Y) = q11EdgeS001G006082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G006082F01LogK : Int := 4
def q11EdgeS001G006082F01LogDown : Rat := ((523684824923 : Rat) / 549755813888)
def q11EdgeS001G006082F01LogUp : Rat := ((1047369649847 : Rat) / 1099511627776)
def q11EdgeS001G006082F01LogY : Rat := ((-26070988965 : Rat) / 1073440638811)
theorem q11EdgeS001G006082F01LogK_exact : logRed q11EdgeS001G006082F01LogArgument = q11EdgeS001G006082F01LogK := by
  have hBridge1 : q11EdgeS001G006082F01LogArgument = N3.frac (382001638549317807097485193906267828894582121) (25063694290973776644765473509653828025000000) := rfl
  have hInt2 : (25063694290973776644765473509653828025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3087517090988789287175838533011624367855719 : Int) * 382001638549317807097485193906267828894582121 + (47057571566035770578560055012307476911804053 : Int) * 25063694290973776644765473509653828025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G006082F01LogArgument.num = (382001638549317807097485193906267828894582121 : Int) ∧ q11EdgeS001G006082F01LogArgument.den = (25063694290973776644765473509653828025000000 : Nat) := N3.canonical hInt2 (-3087517090988789287175838533011624367855719) (47057571566035770578560055012307476911804053) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 382001638549317807097485193906267828894582121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (382001638549317807097485193906267828894582121 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 382001638549317807097485193906267828894582121 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25063694290973776644765473509653828025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25063694290973776644765473509653828025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25063694290973776644765473509653828025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (401019108655580426316247576154461248400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (382001638549317807097485193906267828894582121 : Int) * 1 * (401019108655580426316247576154461248400000000 : Int) = (382001638549317807097485193906267828894582121 : Int) * 25063694290973776644765473509653828025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G006082F01LogArgument / pow2z (4 : Int)) = N3.frac (382001638549317807097485193906267828894582121) (401019108655580426316247576154461248400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (401019108655580426316247576154461248400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401019108655580426316247576154461248399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (382001638549317807097485193906267828894582121 : Int) * 3 ≤ (4 : Int) * 401019108655580426316247576154461248400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 458071518974368283972534722899041506916253637 rfl
  have hBridge42 : (q11EdgeS001G006082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (401019108655580426316247576154461248400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401019108655580426316247576154461248399999999 rfl
  have hInt45 : (2 : Int) * 401019108655580426316247576154461248400000000 ≤ (382001638549317807097485193906267828894582121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343966698336792568659960429409880989883746363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G006082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G006082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G006082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 382001638549317807097485193906267828894582121 : Int) - (Nat.log2 25063694290973776644765473509653828025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G006082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G006082F01LogDown_exact : rdn (q11EdgeS001G006082F01LogArgument / pow2z q11EdgeS001G006082F01LogK) = q11EdgeS001G006082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G006082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G006082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F01LogArgument = N3.frac (382001638549317807097485193906267828894582121) (25063694290973776644765473509653828025000000) := rfl
  have hInt10 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (401019108655580426316247576154461248400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382001638549317807097485193906267828894582121 : Int) * 1 * (401019108655580426316247576154461248400000000 : Int) = (382001638549317807097485193906267828894582121 : Int) * 25063694290973776644765473509653828025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F01LogArgument / pow2z q11EdgeS001G006082F01LogK) = N3.frac (382001638549317807097485193906267828894582121) (401019108655580426316247576154461248400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (401019108655580426316247576154461248400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1047369649846 : Int) * 401019108655580426316247576154461248400000000 ≤ (382001638549317807097485193906267828894582121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 309314411359083970395239569419406821616592896 rfl
  have hInt18 : (382001638549317807097485193906267828894582121 : Int) * 1099511627776 < ((1047369649846 : Int)+1) * 401019108655580426316247576154461248400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91704697296496455921008006735054426783407103 rfl
  have hBridge19 : (rdn (q11EdgeS001G006082F01LogArgument / pow2z q11EdgeS001G006082F01LogK)) = N3.frac (1047369649846) 1099511627776 := root129_rdn_cert (1047369649846 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082F01LogDown = N3.frac (523684824923) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047369649846 : Int) * 549755813888 = (523684824923 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G006082F01LogArgument / pow2z q11EdgeS001G006082F01LogK)) = q11EdgeS001G006082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082F01LogUp_exact : rup (q11EdgeS001G006082F01LogArgument / pow2z q11EdgeS001G006082F01LogK) = q11EdgeS001G006082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G006082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G006082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F01LogArgument = N3.frac (382001638549317807097485193906267828894582121) (25063694290973776644765473509653828025000000) := rfl
  have hInt10 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (401019108655580426316247576154461248400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382001638549317807097485193906267828894582121 : Int) * 1 * (401019108655580426316247576154461248400000000 : Int) = (382001638549317807097485193906267828894582121 : Int) * 25063694290973776644765473509653828025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F01LogArgument / pow2z q11EdgeS001G006082F01LogK) = N3.frac (382001638549317807097485193906267828894582121) (401019108655580426316247576154461248400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (401019108655580426316247576154461248400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1047369649847 : Int)-1) * 401019108655580426316247576154461248400000000 < (382001638549317807097485193906267828894582121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309314411359083970395239569419406821616592895 rfl
  have hInt18 : (382001638549317807097485193906267828894582121 : Int) * 1099511627776 ≤ (1047369649847 : Int) * 401019108655580426316247576154461248400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91704697296496455921008006735054426783407104 rfl
  have hBridge19 : (rup (q11EdgeS001G006082F01LogArgument / pow2z q11EdgeS001G006082F01LogK)) = N3.frac (1047369649847) 1099511627776 := root129_rup_cert (1047369649847 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082F01LogUp = N3.frac (1047369649847) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047369649847 : Int) * 1099511627776 = (1047369649847 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G006082F01LogArgument / pow2z q11EdgeS001G006082F01LogK)) = q11EdgeS001G006082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082F01LogY_exact : logCoordinate q11EdgeS001G006082F01LogDown = q11EdgeS001G006082F01LogY := by
  have hBridge1 : q11EdgeS001G006082F01LogDown = N3.frac (523684824923) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((523684824923 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-26070988965 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G006082F01LogDown - (1 : Rat)) = N3.frac (-26070988965) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((523684824923 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1073440638811 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G006082F01LogDown + (1 : Rat)) = N3.frac (1073440638811) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-26070988965 : Int) * 549755813888 * (1073440638811 : Int) = (-26070988965 : Int) * 549755813888 * (1073440638811 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G006082F01LogDown - (1 : Rat)) / (q11EdgeS001G006082F01LogDown + (1 : Rat))) = N3.frac (-26070988965) (1073440638811) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G006082F01LogDown = ((q11EdgeS001G006082F01LogDown - (1 : Rat)) / (q11EdgeS001G006082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G006082F01LogDown = N3.frac (-26070988965) (1073440638811) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G006082F01LogY = N3.frac (-26070988965) (1073440638811) := rfl
  have hInt23 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-26070988965 : Int) * 1073440638811 = (-26070988965 : Int) * 1073440638811 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G006082F01LogDown = q11EdgeS001G006082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G006082F01LogH0 : Rat := ((22349017201145905139909367812946720914459330219729921760305145120496113474925594624747052338387012243107720186825934414436 : Rat) / 22344622144763815024666250838477742185036117962874632818460803987456722970641587466453527383718030724071188309356359658611)
def q11EdgeS001G006082F01LogH1 : Rat := ((19398613665551506731771110929469407527294771631708705112008083204452953302756948656202334762352651 : Rat) / 58175242694234196412782083094204149623257448249484379797667648917650766426077551872462850666390273)
def q11EdgeS001G006082F01LogH2 : Rat := ((16836193688753672784697462719531373145795246279850797979020270672402120096 : Rat) / 84145498451157190025023836147509839465533730669292251762425636219000439855)
def q11EdgeS001G006082F01LogH3 : Rat := ((14611813410224860146190558041231979431506458724551 : Rat) / 102235766429353923155514820519009723608720358789757)
def q11EdgeS001G006082F01LogH4 : Rat := ((12681140123751163720371956 : Rat) / 114075205700045808189878379)
def q11EdgeS001G006082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082F01LogP1 : Rat := ((679696465613151771225 : Rat) / 1152274805050967759493721)
def q11EdgeS001G006082F01LogP2 : Rat := ((461987285367010408196197533806354738000625 : Rat) / 1327737226355245755266426240506619787126238425841)
def q11EdgeS001G006082F01LogP3 : Rat := ((314011125022171524375374446138406085118369204056379033907015625 : Rat) / 1529918153657403455000433384500178899373340557623495486589557022163644361)
def q11EdgeS001G006082F01LogP4 : Rat := ((213432251840779509233302731658126620211811707150630681297375918412306587422500390625 : Rat) / 1762886142249521103417638881642549988583559037863163024171746936898508073517501571892813656557281)
def q11EdgeS001G006082F01LogP5 : Rat := ((145069147224033938523024949753958063953177186944094129503968225634287725286453850884773062554973134765625 : Rat) / 2031329285887619547696931894407067471366919814806784801678254907950611179149235224223047943974366429461017119032396332601)
def q11EdgeS001G006082F01LogP6 : Rat := ((98602986637689835624644080749473424213724474351807350092133666994430397883877762682682772115059744557913417529458593994140625 : Rat) / 2340649556890478368732342618274611901733190387673044398754918704022104136843388709780611594071964836498298220236144061168172740303285360887098321)
theorem q11EdgeS001G006082F01LogH6_exact : hsum (q11EdgeS001G006082F01LogY ^ 2) 6 0 = q11EdgeS001G006082F01LogH6 := by
  have hBridge1 : q11EdgeS001G006082F01LogY = N3.frac (-26070988965) (1073440638811) := rfl
  have hInt2 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26070988965 : Int) * (-26070988965 : Int) * (1152274805050967759493721 : Int) = (679696465613151771225 : Int) * 1073440638811 * 1073440638811 := rfl
  have hBridge6 : (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) = N3.frac (679696465613151771225) (1152274805050967759493721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F01LogY ^ 2) = (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) := pow_two q11EdgeS001G006082F01LogY
  have hBridge8 : (q11EdgeS001G006082F01LogY ^ 2) = N3.frac (679696465613151771225) (1152274805050967759493721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G006082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G006082F01LogH5_exact : hsum (q11EdgeS001G006082F01LogY ^ 2) 5 1 = q11EdgeS001G006082F01LogH5 := by
  have hBridge1 : q11EdgeS001G006082F01LogY = N3.frac (-26070988965) (1073440638811) := rfl
  have hInt2 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26070988965 : Int) * (-26070988965 : Int) * (1152274805050967759493721 : Int) = (679696465613151771225 : Int) * 1073440638811 * 1073440638811 := rfl
  have hBridge6 : (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) = N3.frac (679696465613151771225) (1152274805050967759493721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F01LogY ^ 2) = (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) := pow_two q11EdgeS001G006082F01LogY
  have hBridge8 : (q11EdgeS001G006082F01LogY ^ 2) = N3.frac (679696465613151771225) (1152274805050967759493721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (679696465613151771225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1152274805050967759493721 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G006082F01LogY ^ 2) * q11EdgeS001G006082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082F01LogY ^ 2) * q11EdgeS001G006082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082F01LogY ^ 2) * q11EdgeS001G006082F01LogH6)) = q11EdgeS001G006082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F01LogY ^ 2) 5 0 q11EdgeS001G006082F01LogH6 q11EdgeS001G006082F01LogH5 q11EdgeS001G006082F01LogH6_exact hBridge32
theorem q11EdgeS001G006082F01LogH4_exact : hsum (q11EdgeS001G006082F01LogY ^ 2) 4 2 = q11EdgeS001G006082F01LogH4 := by
  have hBridge1 : q11EdgeS001G006082F01LogY = N3.frac (-26070988965) (1073440638811) := rfl
  have hInt2 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26070988965 : Int) * (-26070988965 : Int) * (1152274805050967759493721 : Int) = (679696465613151771225 : Int) * 1073440638811 * 1073440638811 := rfl
  have hBridge6 : (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) = N3.frac (679696465613151771225) (1152274805050967759493721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F01LogY ^ 2) = (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) := pow_two q11EdgeS001G006082F01LogY
  have hBridge8 : (q11EdgeS001G006082F01LogY ^ 2) = N3.frac (679696465613151771225) (1152274805050967759493721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F01LogH4 = N3.frac (12681140123751163720371956) (114075205700045808189878379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12675022855560645354430931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (679696465613151771225 : Int) * (1 : Int) * (12675022855560645354430931 : Int) = (679696465613151771225 : Int) * 1152274805050967759493721 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G006082F01LogY ^ 2) * q11EdgeS001G006082F01LogH5) = N3.frac (679696465613151771225) (12675022855560645354430931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12675022855560645354430931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114075205700045808189878379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12675022855560645354430931 + (679696465613151771225 : Int) * 9) * (114075205700045808189878379 : Int) = (12681140123751163720371956 : Int) * 9 * 12675022855560645354430931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082F01LogY ^ 2) * q11EdgeS001G006082F01LogH5)) = N3.frac (12681140123751163720371956) (114075205700045808189878379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114075205700045808189878379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114075205700045808189878379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12681140123751163720371956 : Int) * 114075205700045808189878379 = (12681140123751163720371956 : Int) * 114075205700045808189878379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082F01LogY ^ 2) * q11EdgeS001G006082F01LogH5)) = q11EdgeS001G006082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F01LogY ^ 2) 4 1 q11EdgeS001G006082F01LogH5 q11EdgeS001G006082F01LogH4 q11EdgeS001G006082F01LogH5_exact hBridge32
theorem q11EdgeS001G006082F01LogH3_exact : hsum (q11EdgeS001G006082F01LogY ^ 2) 3 3 = q11EdgeS001G006082F01LogH3 := by
  have hBridge1 : q11EdgeS001G006082F01LogY = N3.frac (-26070988965) (1073440638811) := rfl
  have hInt2 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26070988965 : Int) * (-26070988965 : Int) * (1152274805050967759493721 : Int) = (679696465613151771225 : Int) * 1073440638811 * 1073440638811 := rfl
  have hBridge6 : (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) = N3.frac (679696465613151771225) (1152274805050967759493721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F01LogY ^ 2) = (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) := pow_two q11EdgeS001G006082F01LogY
  have hBridge8 : (q11EdgeS001G006082F01LogY ^ 2) = N3.frac (679696465613151771225) (1152274805050967759493721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F01LogH3 = N3.frac (14611813410224860146190558041231979431506458724551) (102235766429353923155514820519009723608720358789757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F01LogH4 = N3.frac (12681140123751163720371956) (114075205700045808189878379) := rfl
  have hInt19 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (114075205700045808189878379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14605109489907703307930688645572817658388622684251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (679696465613151771225 : Int) * (12681140123751163720371956 : Int) * (14605109489907703307930688645572817658388622684251 : Int) = (957702902450976894267056522737396159690862900 : Int) * 1152274805050967759493721 * 114075205700045808189878379 := rfl
  have hBridge23 : ((q11EdgeS001G006082F01LogY ^ 2) * q11EdgeS001G006082F01LogH4) = N3.frac (957702902450976894267056522737396159690862900) (14605109489907703307930688645572817658388622684251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14605109489907703307930688645572817658388622684251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (102235766429353923155514820519009723608720358789757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14605109489907703307930688645572817658388622684251 + (957702902450976894267056522737396159690862900 : Int) * 7) * (102235766429353923155514820519009723608720358789757 : Int) = (14611813410224860146190558041231979431506458724551 : Int) * 7 * 14605109489907703307930688645572817658388622684251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082F01LogY ^ 2) * q11EdgeS001G006082F01LogH4)) = N3.frac (14611813410224860146190558041231979431506458724551) (102235766429353923155514820519009723608720358789757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102235766429353923155514820519009723608720358789757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (102235766429353923155514820519009723608720358789757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14611813410224860146190558041231979431506458724551 : Int) * 102235766429353923155514820519009723608720358789757 = (14611813410224860146190558041231979431506458724551 : Int) * 102235766429353923155514820519009723608720358789757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082F01LogY ^ 2) * q11EdgeS001G006082F01LogH4)) = q11EdgeS001G006082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F01LogY ^ 2) 3 2 q11EdgeS001G006082F01LogH4 q11EdgeS001G006082F01LogH3 q11EdgeS001G006082F01LogH4_exact hBridge32
theorem q11EdgeS001G006082F01LogH2_exact : hsum (q11EdgeS001G006082F01LogY ^ 2) 2 4 = q11EdgeS001G006082F01LogH2 := by
  have hBridge1 : q11EdgeS001G006082F01LogY = N3.frac (-26070988965) (1073440638811) := rfl
  have hInt2 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26070988965 : Int) * (-26070988965 : Int) * (1152274805050967759493721 : Int) = (679696465613151771225 : Int) * 1073440638811 * 1073440638811 := rfl
  have hBridge6 : (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) = N3.frac (679696465613151771225) (1152274805050967759493721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F01LogY ^ 2) = (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) := pow_two q11EdgeS001G006082F01LogY
  have hBridge8 : (q11EdgeS001G006082F01LogY ^ 2) = N3.frac (679696465613151771225) (1152274805050967759493721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F01LogH2 = N3.frac (16836193688753672784697462719531373145795246279850797979020270672402120096) (84145498451157190025023836147509839465533730669292251762425636219000439855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F01LogH3 = N3.frac (14611813410224860146190558041231979431506458724551) (102235766429353923155514820519009723608720358789757) := rfl
  have hInt19 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (102235766429353923155514820519009723608720358789757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16829099690231438005004767229501967893106746133858450352485127243800087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (679696465613151771225 : Int) * (14611813410224860146190558041231979431506458724551 : Int) * (16829099690231438005004767229501967893106746133858450352485127243800087971 : Int) = (1418799704446955938539098005881050537700029198469525307028685720406425 : Int) * 1152274805050967759493721 * 102235766429353923155514820519009723608720358789757 := rfl
  have hBridge23 : ((q11EdgeS001G006082F01LogY ^ 2) * q11EdgeS001G006082F01LogH3) = N3.frac (1418799704446955938539098005881050537700029198469525307028685720406425) (16829099690231438005004767229501967893106746133858450352485127243800087971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16829099690231438005004767229501967893106746133858450352485127243800087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84145498451157190025023836147509839465533730669292251762425636219000439855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16829099690231438005004767229501967893106746133858450352485127243800087971 + (1418799704446955938539098005881050537700029198469525307028685720406425 : Int) * 5) * (84145498451157190025023836147509839465533730669292251762425636219000439855 : Int) = (16836193688753672784697462719531373145795246279850797979020270672402120096 : Int) * 5 * 16829099690231438005004767229501967893106746133858450352485127243800087971 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082F01LogY ^ 2) * q11EdgeS001G006082F01LogH3)) = N3.frac (16836193688753672784697462719531373145795246279850797979020270672402120096) (84145498451157190025023836147509839465533730669292251762425636219000439855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84145498451157190025023836147509839465533730669292251762425636219000439855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84145498451157190025023836147509839465533730669292251762425636219000439855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16836193688753672784697462719531373145795246279850797979020270672402120096 : Int) * 84145498451157190025023836147509839465533730669292251762425636219000439855 = (16836193688753672784697462719531373145795246279850797979020270672402120096 : Int) * 84145498451157190025023836147509839465533730669292251762425636219000439855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082F01LogY ^ 2) * q11EdgeS001G006082F01LogH3)) = q11EdgeS001G006082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F01LogY ^ 2) 2 3 q11EdgeS001G006082F01LogH3 q11EdgeS001G006082F01LogH2 q11EdgeS001G006082F01LogH3_exact hBridge32
theorem q11EdgeS001G006082F01LogH1_exact : hsum (q11EdgeS001G006082F01LogY ^ 2) 1 5 = q11EdgeS001G006082F01LogH1 := by
  have hBridge1 : q11EdgeS001G006082F01LogY = N3.frac (-26070988965) (1073440638811) := rfl
  have hInt2 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26070988965 : Int) * (-26070988965 : Int) * (1152274805050967759493721 : Int) = (679696465613151771225 : Int) * 1073440638811 * 1073440638811 := rfl
  have hBridge6 : (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) = N3.frac (679696465613151771225) (1152274805050967759493721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F01LogY ^ 2) = (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) := pow_two q11EdgeS001G006082F01LogY
  have hBridge8 : (q11EdgeS001G006082F01LogY ^ 2) = N3.frac (679696465613151771225) (1152274805050967759493721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F01LogH1 = N3.frac (19398613665551506731771110929469407527294771631708705112008083204452953302756948656202334762352651) (58175242694234196412782083094204149623257448249484379797667648917650766426077551872462850666390273) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F01LogH2 = N3.frac (16836193688753672784697462719531373145795246279850797979020270672402120096) (84145498451157190025023836147509839465533730669292251762425636219000439855) := rfl
  have hInt19 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84145498451157190025023836147509839465533730669292251762425636219000439855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19391747564744732137594027698068049874419149416494793265889216305883588808692517290820950222130091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (679696465613151771225 : Int) * (16836193688753672784697462719531373145795246279850797979020270672402120096 : Int) * (19391747564744732137594027698068049874419149416494793265889216305883588808692517290820950222130091 : Int) = (2288700268924864725694410467119217625207405071303948706288966189788164688143788460461513407520 : Int) * 1152274805050967759493721 * 84145498451157190025023836147509839465533730669292251762425636219000439855 := rfl
  have hBridge23 : ((q11EdgeS001G006082F01LogY ^ 2) * q11EdgeS001G006082F01LogH2) = N3.frac (2288700268924864725694410467119217625207405071303948706288966189788164688143788460461513407520) (19391747564744732137594027698068049874419149416494793265889216305883588808692517290820950222130091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19391747564744732137594027698068049874419149416494793265889216305883588808692517290820950222130091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58175242694234196412782083094204149623257448249484379797667648917650766426077551872462850666390273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19391747564744732137594027698068049874419149416494793265889216305883588808692517290820950222130091 + (2288700268924864725694410467119217625207405071303948706288966189788164688143788460461513407520 : Int) * 3) * (58175242694234196412782083094204149623257448249484379797667648917650766426077551872462850666390273 : Int) = (19398613665551506731771110929469407527294771631708705112008083204452953302756948656202334762352651 : Int) * 3 * 19391747564744732137594027698068049874419149416494793265889216305883588808692517290820950222130091 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082F01LogY ^ 2) * q11EdgeS001G006082F01LogH2)) = N3.frac (19398613665551506731771110929469407527294771631708705112008083204452953302756948656202334762352651) (58175242694234196412782083094204149623257448249484379797667648917650766426077551872462850666390273) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58175242694234196412782083094204149623257448249484379797667648917650766426077551872462850666390273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58175242694234196412782083094204149623257448249484379797667648917650766426077551872462850666390273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19398613665551506731771110929469407527294771631708705112008083204452953302756948656202334762352651 : Int) * 58175242694234196412782083094204149623257448249484379797667648917650766426077551872462850666390273 = (19398613665551506731771110929469407527294771631708705112008083204452953302756948656202334762352651 : Int) * 58175242694234196412782083094204149623257448249484379797667648917650766426077551872462850666390273 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082F01LogY ^ 2) * q11EdgeS001G006082F01LogH2)) = q11EdgeS001G006082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F01LogY ^ 2) 1 4 q11EdgeS001G006082F01LogH2 q11EdgeS001G006082F01LogH1 q11EdgeS001G006082F01LogH2_exact hBridge32
theorem q11EdgeS001G006082F01LogH0_exact : hsum (q11EdgeS001G006082F01LogY ^ 2) 0 6 = q11EdgeS001G006082F01LogH0 := by
  have hBridge1 : q11EdgeS001G006082F01LogY = N3.frac (-26070988965) (1073440638811) := rfl
  have hInt2 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26070988965 : Int) * (-26070988965 : Int) * (1152274805050967759493721 : Int) = (679696465613151771225 : Int) * 1073440638811 * 1073440638811 := rfl
  have hBridge6 : (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) = N3.frac (679696465613151771225) (1152274805050967759493721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F01LogY ^ 2) = (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) := pow_two q11EdgeS001G006082F01LogY
  have hBridge8 : (q11EdgeS001G006082F01LogY ^ 2) = N3.frac (679696465613151771225) (1152274805050967759493721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F01LogH0 = N3.frac (22349017201145905139909367812946720914459330219729921760305145120496113474925594624747052338387012243107720186825934414436) (22344622144763815024666250838477742185036117962874632818460803987456722970641587466453527383718030724071188309356359658611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F01LogH1 = N3.frac (19398613665551506731771110929469407527294771631708705112008083204452953302756948656202334762352651) (58175242694234196412782083094204149623257448249484379797667648917650766426077551872462850666390273) := rfl
  have hInt19 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58175242694234196412782083094204149623257448249484379797667648917650766426077551872462850666390273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22344622144763815024666250838477742185036117962874632818460803987456722970641587466453527383718030724071188309356359658611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (679696465613151771225 : Int) * (19398613665551506731771110929469407527294771631708705112008083204452953302756948656202334762352651 : Int) * (22344622144763815024666250838477742185036117962874632818460803987456722970641587466453527383718030724071188309356359658611 : Int) = (4395056382090115243116974468978729423212256855288941844341133039390504284007158293524954668981519036531877469574755825 : Int) * 1152274805050967759493721 * 58175242694234196412782083094204149623257448249484379797667648917650766426077551872462850666390273 := rfl
  have hBridge23 : ((q11EdgeS001G006082F01LogY ^ 2) * q11EdgeS001G006082F01LogH1) = N3.frac (4395056382090115243116974468978729423212256855288941844341133039390504284007158293524954668981519036531877469574755825) (22344622144763815024666250838477742185036117962874632818460803987456722970641587466453527383718030724071188309356359658611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22344622144763815024666250838477742185036117962874632818460803987456722970641587466453527383718030724071188309356359658611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22344622144763815024666250838477742185036117962874632818460803987456722970641587466453527383718030724071188309356359658611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22344622144763815024666250838477742185036117962874632818460803987456722970641587466453527383718030724071188309356359658611 + (4395056382090115243116974468978729423212256855288941844341133039390504284007158293524954668981519036531877469574755825 : Int) * 1) * (22344622144763815024666250838477742185036117962874632818460803987456722970641587466453527383718030724071188309356359658611 : Int) = (22349017201145905139909367812946720914459330219729921760305145120496113474925594624747052338387012243107720186825934414436 : Int) * 1 * 22344622144763815024666250838477742185036117962874632818460803987456722970641587466453527383718030724071188309356359658611 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082F01LogY ^ 2) * q11EdgeS001G006082F01LogH1)) = N3.frac (22349017201145905139909367812946720914459330219729921760305145120496113474925594624747052338387012243107720186825934414436) (22344622144763815024666250838477742185036117962874632818460803987456722970641587466453527383718030724071188309356359658611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22344622144763815024666250838477742185036117962874632818460803987456722970641587466453527383718030724071188309356359658611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22344622144763815024666250838477742185036117962874632818460803987456722970641587466453527383718030724071188309356359658611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22349017201145905139909367812946720914459330219729921760305145120496113474925594624747052338387012243107720186825934414436 : Int) * 22344622144763815024666250838477742185036117962874632818460803987456722970641587466453527383718030724071188309356359658611 = (22349017201145905139909367812946720914459330219729921760305145120496113474925594624747052338387012243107720186825934414436 : Int) * 22344622144763815024666250838477742185036117962874632818460803987456722970641587466453527383718030724071188309356359658611 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082F01LogY ^ 2) * q11EdgeS001G006082F01LogH1)) = q11EdgeS001G006082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F01LogY ^ 2) 0 5 q11EdgeS001G006082F01LogH1 q11EdgeS001G006082F01LogH0 q11EdgeS001G006082F01LogH1_exact hBridge32
theorem q11EdgeS001G006082F01LogP0_exact : (q11EdgeS001G006082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G006082F01LogP0 := by
  have hBridge1 : q11EdgeS001G006082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G006082F01LogP1_exact : (q11EdgeS001G006082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G006082F01LogP1 := by
  have hBridge1 : q11EdgeS001G006082F01LogP1 = N3.frac (679696465613151771225) (1152274805050967759493721) := rfl
  have hBridge2 : q11EdgeS001G006082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082F01LogY = N3.frac (-26070988965) (1073440638811) := rfl
  have hInt4 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26070988965 : Int) * (-26070988965 : Int) * (1152274805050967759493721 : Int) = (679696465613151771225 : Int) * 1073440638811 * 1073440638811 := rfl
  have hBridge8 : (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) = N3.frac (679696465613151771225) (1152274805050967759493721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F01LogY ^ 2) = (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) := pow_two q11EdgeS001G006082F01LogY
  have hBridge10 : (q11EdgeS001G006082F01LogY ^ 2) = N3.frac (679696465613151771225) (1152274805050967759493721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (679696465613151771225 : Int) * (1152274805050967759493721 : Int) = (679696465613151771225 : Int) * 1 * 1152274805050967759493721 := rfl
  have hBridge15 : (q11EdgeS001G006082F01LogP0 * (q11EdgeS001G006082F01LogY ^ 2)) = N3.frac (679696465613151771225) (1152274805050967759493721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (679696465613151771225 : Int) * 1152274805050967759493721 = (679696465613151771225 : Int) * 1152274805050967759493721 := rfl
  have hBridge19 : (q11EdgeS001G006082F01LogP0 * (q11EdgeS001G006082F01LogY ^ 2)) = q11EdgeS001G006082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F01LogY ^ 2) 0 q11EdgeS001G006082F01LogP0 q11EdgeS001G006082F01LogP1 q11EdgeS001G006082F01LogP0_exact hBridge19
theorem q11EdgeS001G006082F01LogP2_exact : (q11EdgeS001G006082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G006082F01LogP2 := by
  have hBridge1 : q11EdgeS001G006082F01LogP2 = N3.frac (461987285367010408196197533806354738000625) (1327737226355245755266426240506619787126238425841) := rfl
  have hBridge2 : q11EdgeS001G006082F01LogP1 = N3.frac (679696465613151771225) (1152274805050967759493721) := rfl
  have hBridge3 : q11EdgeS001G006082F01LogY = N3.frac (-26070988965) (1073440638811) := rfl
  have hInt4 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26070988965 : Int) * (-26070988965 : Int) * (1152274805050967759493721 : Int) = (679696465613151771225 : Int) * 1073440638811 * 1073440638811 := rfl
  have hBridge8 : (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) = N3.frac (679696465613151771225) (1152274805050967759493721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F01LogY ^ 2) = (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) := pow_two q11EdgeS001G006082F01LogY
  have hBridge10 : (q11EdgeS001G006082F01LogY ^ 2) = N3.frac (679696465613151771225) (1152274805050967759493721) := hBridge9.trans hBridge8
  have hInt11 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1327737226355245755266426240506619787126238425841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (679696465613151771225 : Int) * (679696465613151771225 : Int) * (1327737226355245755266426240506619787126238425841 : Int) = (461987285367010408196197533806354738000625 : Int) * 1152274805050967759493721 * 1152274805050967759493721 := rfl
  have hBridge15 : (q11EdgeS001G006082F01LogP1 * (q11EdgeS001G006082F01LogY ^ 2)) = N3.frac (461987285367010408196197533806354738000625) (1327737226355245755266426240506619787126238425841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1327737226355245755266426240506619787126238425841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1327737226355245755266426240506619787126238425841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (461987285367010408196197533806354738000625 : Int) * 1327737226355245755266426240506619787126238425841 = (461987285367010408196197533806354738000625 : Int) * 1327737226355245755266426240506619787126238425841 := rfl
  have hBridge19 : (q11EdgeS001G006082F01LogP1 * (q11EdgeS001G006082F01LogY ^ 2)) = q11EdgeS001G006082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F01LogY ^ 2) 1 q11EdgeS001G006082F01LogP1 q11EdgeS001G006082F01LogP2 q11EdgeS001G006082F01LogP1_exact hBridge19
theorem q11EdgeS001G006082F01LogP3_exact : (q11EdgeS001G006082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G006082F01LogP3 := by
  have hBridge1 : q11EdgeS001G006082F01LogP3 = N3.frac (314011125022171524375374446138406085118369204056379033907015625) (1529918153657403455000433384500178899373340557623495486589557022163644361) := rfl
  have hBridge2 : q11EdgeS001G006082F01LogP2 = N3.frac (461987285367010408196197533806354738000625) (1327737226355245755266426240506619787126238425841) := rfl
  have hBridge3 : q11EdgeS001G006082F01LogY = N3.frac (-26070988965) (1073440638811) := rfl
  have hInt4 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26070988965 : Int) * (-26070988965 : Int) * (1152274805050967759493721 : Int) = (679696465613151771225 : Int) * 1073440638811 * 1073440638811 := rfl
  have hBridge8 : (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) = N3.frac (679696465613151771225) (1152274805050967759493721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F01LogY ^ 2) = (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) := pow_two q11EdgeS001G006082F01LogY
  have hBridge10 : (q11EdgeS001G006082F01LogY ^ 2) = N3.frac (679696465613151771225) (1152274805050967759493721) := hBridge9.trans hBridge8
  have hInt11 : (1327737226355245755266426240506619787126238425841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1529918153657403455000433384500178899373340557623495486589557022163644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (461987285367010408196197533806354738000625 : Int) * (679696465613151771225 : Int) * (1529918153657403455000433384500178899373340557623495486589557022163644361 : Int) = (314011125022171524375374446138406085118369204056379033907015625 : Int) * 1327737226355245755266426240506619787126238425841 * 1152274805050967759493721 := rfl
  have hBridge15 : (q11EdgeS001G006082F01LogP2 * (q11EdgeS001G006082F01LogY ^ 2)) = N3.frac (314011125022171524375374446138406085118369204056379033907015625) (1529918153657403455000433384500178899373340557623495486589557022163644361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1529918153657403455000433384500178899373340557623495486589557022163644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1529918153657403455000433384500178899373340557623495486589557022163644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (314011125022171524375374446138406085118369204056379033907015625 : Int) * 1529918153657403455000433384500178899373340557623495486589557022163644361 = (314011125022171524375374446138406085118369204056379033907015625 : Int) * 1529918153657403455000433384500178899373340557623495486589557022163644361 := rfl
  have hBridge19 : (q11EdgeS001G006082F01LogP2 * (q11EdgeS001G006082F01LogY ^ 2)) = q11EdgeS001G006082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F01LogY ^ 2) 2 q11EdgeS001G006082F01LogP2 q11EdgeS001G006082F01LogP3 q11EdgeS001G006082F01LogP2_exact hBridge19
theorem q11EdgeS001G006082F01LogP4_exact : (q11EdgeS001G006082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G006082F01LogP4 := by
  have hBridge1 : q11EdgeS001G006082F01LogP4 = N3.frac (213432251840779509233302731658126620211811707150630681297375918412306587422500390625) (1762886142249521103417638881642549988583559037863163024171746936898508073517501571892813656557281) := rfl
  have hBridge2 : q11EdgeS001G006082F01LogP3 = N3.frac (314011125022171524375374446138406085118369204056379033907015625) (1529918153657403455000433384500178899373340557623495486589557022163644361) := rfl
  have hBridge3 : q11EdgeS001G006082F01LogY = N3.frac (-26070988965) (1073440638811) := rfl
  have hInt4 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26070988965 : Int) * (-26070988965 : Int) * (1152274805050967759493721 : Int) = (679696465613151771225 : Int) * 1073440638811 * 1073440638811 := rfl
  have hBridge8 : (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) = N3.frac (679696465613151771225) (1152274805050967759493721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F01LogY ^ 2) = (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) := pow_two q11EdgeS001G006082F01LogY
  have hBridge10 : (q11EdgeS001G006082F01LogY ^ 2) = N3.frac (679696465613151771225) (1152274805050967759493721) := hBridge9.trans hBridge8
  have hInt11 : (1529918153657403455000433384500178899373340557623495486589557022163644361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1762886142249521103417638881642549988583559037863163024171746936898508073517501571892813656557281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (314011125022171524375374446138406085118369204056379033907015625 : Int) * (679696465613151771225 : Int) * (1762886142249521103417638881642549988583559037863163024171746936898508073517501571892813656557281 : Int) = (213432251840779509233302731658126620211811707150630681297375918412306587422500390625 : Int) * 1529918153657403455000433384500178899373340557623495486589557022163644361 * 1152274805050967759493721 := rfl
  have hBridge15 : (q11EdgeS001G006082F01LogP3 * (q11EdgeS001G006082F01LogY ^ 2)) = N3.frac (213432251840779509233302731658126620211811707150630681297375918412306587422500390625) (1762886142249521103417638881642549988583559037863163024171746936898508073517501571892813656557281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1762886142249521103417638881642549988583559037863163024171746936898508073517501571892813656557281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1762886142249521103417638881642549988583559037863163024171746936898508073517501571892813656557281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (213432251840779509233302731658126620211811707150630681297375918412306587422500390625 : Int) * 1762886142249521103417638881642549988583559037863163024171746936898508073517501571892813656557281 = (213432251840779509233302731658126620211811707150630681297375918412306587422500390625 : Int) * 1762886142249521103417638881642549988583559037863163024171746936898508073517501571892813656557281 := rfl
  have hBridge19 : (q11EdgeS001G006082F01LogP3 * (q11EdgeS001G006082F01LogY ^ 2)) = q11EdgeS001G006082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F01LogY ^ 2) 3 q11EdgeS001G006082F01LogP3 q11EdgeS001G006082F01LogP4 q11EdgeS001G006082F01LogP3_exact hBridge19
theorem q11EdgeS001G006082F01LogP5_exact : (q11EdgeS001G006082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G006082F01LogP5 := by
  have hBridge1 : q11EdgeS001G006082F01LogP5 = N3.frac (145069147224033938523024949753958063953177186944094129503968225634287725286453850884773062554973134765625) (2031329285887619547696931894407067471366919814806784801678254907950611179149235224223047943974366429461017119032396332601) := rfl
  have hBridge2 : q11EdgeS001G006082F01LogP4 = N3.frac (213432251840779509233302731658126620211811707150630681297375918412306587422500390625) (1762886142249521103417638881642549988583559037863163024171746936898508073517501571892813656557281) := rfl
  have hBridge3 : q11EdgeS001G006082F01LogY = N3.frac (-26070988965) (1073440638811) := rfl
  have hInt4 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26070988965 : Int) * (-26070988965 : Int) * (1152274805050967759493721 : Int) = (679696465613151771225 : Int) * 1073440638811 * 1073440638811 := rfl
  have hBridge8 : (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) = N3.frac (679696465613151771225) (1152274805050967759493721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F01LogY ^ 2) = (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) := pow_two q11EdgeS001G006082F01LogY
  have hBridge10 : (q11EdgeS001G006082F01LogY ^ 2) = N3.frac (679696465613151771225) (1152274805050967759493721) := hBridge9.trans hBridge8
  have hInt11 : (1762886142249521103417638881642549988583559037863163024171746936898508073517501571892813656557281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2031329285887619547696931894407067471366919814806784801678254907950611179149235224223047943974366429461017119032396332601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213432251840779509233302731658126620211811707150630681297375918412306587422500390625 : Int) * (679696465613151771225 : Int) * (2031329285887619547696931894407067471366919814806784801678254907950611179149235224223047943974366429461017119032396332601 : Int) = (145069147224033938523024949753958063953177186944094129503968225634287725286453850884773062554973134765625 : Int) * 1762886142249521103417638881642549988583559037863163024171746936898508073517501571892813656557281 * 1152274805050967759493721 := rfl
  have hBridge15 : (q11EdgeS001G006082F01LogP4 * (q11EdgeS001G006082F01LogY ^ 2)) = N3.frac (145069147224033938523024949753958063953177186944094129503968225634287725286453850884773062554973134765625) (2031329285887619547696931894407067471366919814806784801678254907950611179149235224223047943974366429461017119032396332601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2031329285887619547696931894407067471366919814806784801678254907950611179149235224223047943974366429461017119032396332601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2031329285887619547696931894407067471366919814806784801678254907950611179149235224223047943974366429461017119032396332601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (145069147224033938523024949753958063953177186944094129503968225634287725286453850884773062554973134765625 : Int) * 2031329285887619547696931894407067471366919814806784801678254907950611179149235224223047943974366429461017119032396332601 = (145069147224033938523024949753958063953177186944094129503968225634287725286453850884773062554973134765625 : Int) * 2031329285887619547696931894407067471366919814806784801678254907950611179149235224223047943974366429461017119032396332601 := rfl
  have hBridge19 : (q11EdgeS001G006082F01LogP4 * (q11EdgeS001G006082F01LogY ^ 2)) = q11EdgeS001G006082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F01LogY ^ 2) 4 q11EdgeS001G006082F01LogP4 q11EdgeS001G006082F01LogP5 q11EdgeS001G006082F01LogP4_exact hBridge19
theorem q11EdgeS001G006082F01LogP6_exact : (q11EdgeS001G006082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G006082F01LogP6 := by
  have hBridge1 : q11EdgeS001G006082F01LogP6 = N3.frac (98602986637689835624644080749473424213724474351807350092133666994430397883877762682682772115059744557913417529458593994140625) (2340649556890478368732342618274611901733190387673044398754918704022104136843388709780611594071964836498298220236144061168172740303285360887098321) := rfl
  have hBridge2 : q11EdgeS001G006082F01LogP5 = N3.frac (145069147224033938523024949753958063953177186944094129503968225634287725286453850884773062554973134765625) (2031329285887619547696931894407067471366919814806784801678254907950611179149235224223047943974366429461017119032396332601) := rfl
  have hBridge3 : q11EdgeS001G006082F01LogY = N3.frac (-26070988965) (1073440638811) := rfl
  have hInt4 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26070988965 : Int) * (-26070988965 : Int) * (1152274805050967759493721 : Int) = (679696465613151771225 : Int) * 1073440638811 * 1073440638811 := rfl
  have hBridge8 : (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) = N3.frac (679696465613151771225) (1152274805050967759493721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F01LogY ^ 2) = (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) := pow_two q11EdgeS001G006082F01LogY
  have hBridge10 : (q11EdgeS001G006082F01LogY ^ 2) = N3.frac (679696465613151771225) (1152274805050967759493721) := hBridge9.trans hBridge8
  have hInt11 : (2031329285887619547696931894407067471366919814806784801678254907950611179149235224223047943974366429461017119032396332601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2340649556890478368732342618274611901733190387673044398754918704022104136843388709780611594071964836498298220236144061168172740303285360887098321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145069147224033938523024949753958063953177186944094129503968225634287725286453850884773062554973134765625 : Int) * (679696465613151771225 : Int) * (2340649556890478368732342618274611901733190387673044398754918704022104136843388709780611594071964836498298220236144061168172740303285360887098321 : Int) = (98602986637689835624644080749473424213724474351807350092133666994430397883877762682682772115059744557913417529458593994140625 : Int) * 2031329285887619547696931894407067471366919814806784801678254907950611179149235224223047943974366429461017119032396332601 * 1152274805050967759493721 := rfl
  have hBridge15 : (q11EdgeS001G006082F01LogP5 * (q11EdgeS001G006082F01LogY ^ 2)) = N3.frac (98602986637689835624644080749473424213724474351807350092133666994430397883877762682682772115059744557913417529458593994140625) (2340649556890478368732342618274611901733190387673044398754918704022104136843388709780611594071964836498298220236144061168172740303285360887098321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2340649556890478368732342618274611901733190387673044398754918704022104136843388709780611594071964836498298220236144061168172740303285360887098321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2340649556890478368732342618274611901733190387673044398754918704022104136843388709780611594071964836498298220236144061168172740303285360887098321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98602986637689835624644080749473424213724474351807350092133666994430397883877762682682772115059744557913417529458593994140625 : Int) * 2340649556890478368732342618274611901733190387673044398754918704022104136843388709780611594071964836498298220236144061168172740303285360887098321 = (98602986637689835624644080749473424213724474351807350092133666994430397883877762682682772115059744557913417529458593994140625 : Int) * 2340649556890478368732342618274611901733190387673044398754918704022104136843388709780611594071964836498298220236144061168172740303285360887098321 := rfl
  have hBridge19 : (q11EdgeS001G006082F01LogP5 * (q11EdgeS001G006082F01LogY ^ 2)) = q11EdgeS001G006082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F01LogY ^ 2) 5 q11EdgeS001G006082F01LogP5 q11EdgeS001G006082F01LogP6 q11EdgeS001G006082F01LogP5_exact hBridge19
def q11EdgeS001G006082F01LogPositive : QI := ⟨((93596083361 : Rat) / 34359738368), ((1497537333777 : Rat) / 549755813888)⟩
theorem q11EdgeS001G006082F01LogPositive_exact : logPos q11EdgeS001G006082F01LogArgument q11EdgeS001G006082F01LogK = q11EdgeS001G006082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G006082F01LogArgument q11EdgeS001G006082F01LogK q11EdgeS001G006082F01LogDown q11EdgeS001G006082F01LogUp q11EdgeS001G006082F01LogY q11EdgeS001G006082F01LogH0 q11EdgeS001G006082F01LogP6 q11EdgeS001G006082F01LogPositive
    q11EdgeS001G006082F01LogDown_exact q11EdgeS001G006082F01LogUp_exact q11EdgeS001G006082F01LogY_exact q11EdgeS001G006082F01LogH0_exact q11EdgeS001G006082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F01LogDown = N3.frac (523684824923) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G006082F01LogUp = N3.frac (1047369649847) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G006082F01LogY = N3.frac (-26070988965) (1073440638811) := rfl
  have hBridge7 : q11EdgeS001G006082F01LogH0 = N3.frac (22349017201145905139909367812946720914459330219729921760305145120496113474925594624747052338387012243107720186825934414436) (22344622144763815024666250838477742185036117962874632818460803987456722970641587466453527383718030724071188309356359658611) := rfl
  have hBridge8 : q11EdgeS001G006082F01LogP6 = N3.frac (98602986637689835624644080749473424213724474351807350092133666994430397883877762682682772115059744557913417529458593994140625) (2340649556890478368732342618274611901733190387673044398754918704022104136843388709780611594071964836498298220236144061168172740303285360887098321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (523684824923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523684824922 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G006082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1073440638811 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073440638810 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-26070988965 : Int) * 1 < (0 : Int) * 1073440638811 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26070988964 rfl
  have hBridge16 : q11EdgeS001G006082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G006082F01LogY) = N3.frac (26070988965) (1073440638811) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-26070988965) (1073440638811))
  have hInt18 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22344622144763815024666250838477742185036117962874632818460803987456722970641587466453527383718030724071188309356359658611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23985625469065686518795180022127911949910133431175697834555630826060200736822163248513005467422564420745901253435365800184861716951521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-26070988965 : Int) * (22349017201145905139909367812946720914459330219729921760305145120496113474925594624747052338387012243107720186825934414436 : Int) * (23985625469065686518795180022127911949910133431175697834555630826060200736822163248513005467422564420745901253435365800184861716951521 : Int) = (-582660980829670078257513909351460145093803907099869815493228813469177769730172981657843717430365242089381270297046674494574692698740 : Int) * 1073440638811 * 22344622144763815024666250838477742185036117962874632818460803987456722970641587466453527383718030724071188309356359658611 := rfl
  have hBridge22 : (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogH0) = N3.frac (-582660980829670078257513909351460145093803907099869815493228813469177769730172981657843717430365242089381270297046674494574692698740) (23985625469065686518795180022127911949910133431175697834555630826060200736822163248513005467422564420745901253435365800184861716951521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23985625469065686518795180022127911949910133431175697834555630826060200736822163248513005467422564420745901253435365800184861716951521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23985625469065686518795180022127911949910133431175697834555630826060200736822163248513005467422564420745901253435365800184861716951521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-582660980829670078257513909351460145093803907099869815493228813469177769730172981657843717430365242089381270297046674494574692698740 : Int) * (23985625469065686518795180022127911949910133431175697834555630826060200736822163248513005467422564420745901253435365800184861716951521 : Int) = (-1165321961659340156515027818702920290187607814199739630986457626938355539460345963315687434860730484178762540594093348989149385397480 : Int) * 1 * 23985625469065686518795180022127911949910133431175697834555630826060200736822163248513005467422564420745901253435365800184861716951521 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogH0)) = N3.frac (-1165321961659340156515027818702920290187607814199739630986457626938355539460345963315687434860730484178762540594093348989149385397480) (23985625469065686518795180022127911949910133431175697834555630826060200736822163248513005467422564420745901253435365800184861716951521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2340649556890478368732342618274611901733190387673044398754918704022104136843388709780611594071964836498298220236144061168172740303285360887098321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2512548355581199186895423068437219722419579447824837519204645346673859699717532937688884793202882954796662409844670848291787205252755043672671495342405536331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26070988965 : Int) * (98602986637689835624644080749473424213724474351807350092133666994430397883877762682682772115059744557913417529458593994140625 : Int) * (2512548355581199186895423068437219722419579447824837519204645346673859699717532937688884793202882954796662409844670848291787205252755043672671495342405536331 : Int) = (2570677376547254157662759711272090572236774572376394952057908565516779619691136502309111348407332310685079511835952566445655509033203125 : Int) * 1073440638811 * 2340649556890478368732342618274611901733190387673044398754918704022104136843388709780611594071964836498298220236144061168172740303285360887098321 := rfl
  have hBridge32 : ((-q11EdgeS001G006082F01LogY) * q11EdgeS001G006082F01LogP6) = N3.frac (2570677376547254157662759711272090572236774572376394952057908565516779619691136502309111348407332310685079511835952566445655509033203125) (2512548355581199186895423068437219722419579447824837519204645346673859699717532937688884793202882954796662409844670848291787205252755043672671495342405536331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1073440638811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-26070988965 : Int) * (-26070988965 : Int) * (1152274805050967759493721 : Int) = (679696465613151771225 : Int) * 1073440638811 * 1073440638811 := rfl
  have hBridge37 : (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) = N3.frac (679696465613151771225) (1152274805050967759493721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G006082F01LogY ^ 2) = (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogY) := pow_two q11EdgeS001G006082F01LogY
  have hBridge39 : (q11EdgeS001G006082F01LogY ^ 2) = N3.frac (679696465613151771225) (1152274805050967759493721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1152274805050967759493721 - (679696465613151771225 : Int) * 1) * (1152274805050967759493721 : Int) = (1151595108585354607722496 : Int) * 1 * 1152274805050967759493721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G006082F01LogY ^ 2)) = N3.frac (1151595108585354607722496) (1152274805050967759493721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2512548355581199186895423068437219722419579447824837519204645346673859699717532937688884793202882954796662409844670848291787205252755043672671495342405536331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1152274805050967759493721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2511066269685122392102703037795860737654693480673342366076921975502973215138459806628527632675937987628679317466915293498189897160758233055012060368895737856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1151595108585354607722496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2570677376547254157662759711272090572236774572376394952057908565516779619691136502309111348407332310685079511835952566445655509033203125 : Int) * 1152274805050967759493721 * (2511066269685122392102703037795860737654693480673342366076921975502973215138459806628527632675937987628679317466915293498189897160758233055012060368895737856 : Int) = (2570677376547254157662759711272090572236774572376394952057908565516779619691136502309111348407332310685079511835952566445655509033203125 : Int) * 2512548355581199186895423068437219722419579447824837519204645346673859699717532937688884793202882954796662409844670848291787205252755043672671495342405536331 * (1151595108585354607722496 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G006082F01LogY) * q11EdgeS001G006082F01LogP6) / ((1 : Rat) - (q11EdgeS001G006082F01LogY ^ 2))) = N3.frac (2570677376547254157662759711272090572236774572376394952057908565516779619691136502309111348407332310685079511835952566445655509033203125) (2511066269685122392102703037795860737654693480673342366076921975502973215138459806628527632675937987628679317466915293498189897160758233055012060368895737856) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2511066269685122392102703037795860737654693480673342366076921975502973215138459806628527632675937987628679317466915293498189897160758233055012060368895737856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1255533134842561196051351518897930368827346740336671183038460987751486607569229903314263816337968993814339658733457646749094948580379116527506030184447868928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2570677376547254157662759711272090572236774572376394952057908565516779619691136502309111348407332310685079511835952566445655509033203125 : Int) * (1255533134842561196051351518897930368827346740336671183038460987751486607569229903314263816337968993814339658733457646749094948580379116527506030184447868928 : Int) = (2570677376547254157662759711272090572236774572376394952057908565516779619691136502309111348407332310685079511835952566445655509033203125 : Int) * 1 * 2511066269685122392102703037795860737654693480673342366076921975502973215138459806628527632675937987628679317466915293498189897160758233055012060368895737856 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G006082F01LogY) * q11EdgeS001G006082F01LogP6) / ((1 : Rat) - (q11EdgeS001G006082F01LogY ^ 2)))) = N3.frac (2570677376547254157662759711272090572236774572376394952057908565516779619691136502309111348407332310685079511835952566445655509033203125) (1255533134842561196051351518897930368827346740336671183038460987751486607569229903314263816337968993814339658733457646749094948580379116527506030184447868928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G006082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G006082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G006082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G006082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1047369649847 : Int) * 549755813888 - (523684824923 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G006082F01LogUp - q11EdgeS001G006082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1047369649846 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (523684824923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1047369649846 : Int) = (1 : Int) * 1099511627776 * (523684824923 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G006082F01LogUp - q11EdgeS001G006082F01LogDown) / q11EdgeS001G006082F01LogDown) = N3.frac (1) (1047369649846) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (23985625469065686518795180022127911949910133431175697834555630826060200736822163248513005467422564420745901253435365800184861716951521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1255533134842561196051351518897930368827346740336671183038460987751486607569229903314263816337968993814339658733457646749094948580379116527506030184447868928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13810864483268173156564866707877234057100814143703383013423070865266352683261528936456901979717658931957736246068034114240044434384170281802566332028926558208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1165321961659340156515027818702920290187607814199739630986457626938355539460345963315687434860730484178762540594093348989149385397480 : Int) * 1255533134842561196051351518897930368827346740336671183038460987751486607569229903314263816337968993814339658733457646749094948580379116527506030184447868928 - (2570677376547254157662759711272090572236774572376394952057908565516779619691136502309111348407332310685079511835952566445655509033203125 : Int) * 23985625469065686518795180022127911949910133431175697834555630826060200736822163248513005467422564420745901253435365800184861716951521) * (13810864483268173156564866707877234057100814143703383013423070865266352683261528936456901979717658931957736246068034114240044434384170281802566332028926558208 : Int) = (-670989535486993133272363923996716363547483484909828656418671182275118978360177384721400094277261821208503345071644110909654602956631507007271169870614089415 : Int) * 23985625469065686518795180022127911949910133431175697834555630826060200736822163248513005467422564420745901253435365800184861716951521 * 1255533134842561196051351518897930368827346740336671183038460987751486607569229903314263816337968993814339658733457646749094948580379116527506030184447868928 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082F01LogY) * q11EdgeS001G006082F01LogP6) / ((1 : Rat) - (q11EdgeS001G006082F01LogY ^ 2))))) = N3.frac (-670989535486993133272363923996716363547483484909828656418671182275118978360177384721400094277261821208503345071644110909654602956631507007271169870614089415) (13810864483268173156564866707877234057100814143703383013423070865266352683261528936456901979717658931957736246068034114240044434384170281802566332028926558208) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G006082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13810864483268173156564866707877234057100814143703383013423070865266352683261528936456901979717658931957736246068034114240044434384170281802566332028926558208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6585533372530066087992127756060235050726325103618327624045882637627769796019329517582369794710950342158191798242585236663839547340474263097079435362304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-670989535486993133272363923996716363547483484909828656418671182275118978360177384721400094277261821208503345071644110909654602956631507007271169870614089415 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 13810864483268173156564866707877234057100814143703383013423070865266352683261528936456901979717658931957736246068034114240044434384170281802566332028926558208) * (6585533372530066087992127756060235050726325103618327624045882637627769796019329517582369794710950342158191798242585236663839547340474263097079435362304000000000000000000000 : Int) = (17939022815324920483219905666700091086513895804477888392959664583876792615272528476640845856218826180085058805145037228724121863861042017636316985381879213691396889629645197 : Int) * 13810864483268173156564866707877234057100814143703383013423070865266352683261528936456901979717658931957736246068034114240044434384170281802566332028926558208 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082F01LogY) * q11EdgeS001G006082F01LogP6) / ((1 : Rat) - (q11EdgeS001G006082F01LogY ^ 2))))) + ((q11EdgeS001G006082F01LogK : Rat) * L2.lo)) = N3.frac (17939022815324920483219905666700091086513895804477888392959664583876792615272528476640845856218826180085058805145037228724121863861042017636316985381879213691396889629645197) (6585533372530066087992127756060235050726325103618327624045882637627769796019329517582369794710950342158191798242585236663839547340474263097079435362304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (23985625469065686518795180022127911949910133431175697834555630826060200736822163248513005467422564420745901253435365800184861716951521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1255533134842561196051351518897930368827346740336671183038460987751486607569229903314263816337968993814339658733457646749094948580379116527506030184447868928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13810864483268173156564866707877234057100814143703383013423070865266352683261528936456901979717658931957736246068034114240044434384170281802566332028926558208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1165321961659340156515027818702920290187607814199739630986457626938355539460345963315687434860730484178762540594093348989149385397480 : Int) * 1255533134842561196051351518897930368827346740336671183038460987751486607569229903314263816337968993814339658733457646749094948580379116527506030184447868928 + (2570677376547254157662759711272090572236774572376394952057908565516779619691136502309111348407332310685079511835952566445655509033203125 : Int) * 23985625469065686518795180022127911949910133431175697834555630826060200736822163248513005467422564420745901253435365800184861716951521) * (13810864483268173156564866707877234057100814143703383013423070865266352683261528936456901979717658931957736246068034114240044434384170281802566332028926558208 : Int) = (-670989535486993133215809021712676772078902771261842663829462141682838289414903396280030942644056818157702895406682800074582853696240550545466748671883620665 : Int) * 23985625469065686518795180022127911949910133431175697834555630826060200736822163248513005467422564420745901253435365800184861716951521 * 1255533134842561196051351518897930368827346740336671183038460987751486607569229903314263816337968993814339658733457646749094948580379116527506030184447868928 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082F01LogY) * q11EdgeS001G006082F01LogP6) / ((1 : Rat) - (q11EdgeS001G006082F01LogY ^ 2))))) = N3.frac (-670989535486993133215809021712676772078902771261842663829462141682838289414903396280030942644056818157702895406682800074582853696240550545466748671883620665) (13810864483268173156564866707877234057100814143703383013423070865266352683261528936456901979717658931957736246068034114240044434384170281802566332028926558208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13810864483268173156564866707877234057100814143703383013423070865266352683261528936456901979717658931957736246068034114240044434384170281802566332028926558208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1047369649846 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13810864483268173156564866707877234057100814143703383013423070865266352683261528936456901979717658931957736246068034114240044434384170281802566332028926558208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-670989535486993133215809021712676772078902771261842663829462141682838289414903396280030942644056818157702895406682800074582853696240550545466748671883620665 : Int) * 1047369649846 + (1 : Int) * 13810864483268173156564866707877234057100814143703383013423070865266352683261528936456901979717658931957736246068034114240044434384170281802566332028926558208) * (13810864483268173156564866707877234057100814143703383013423070865266352683261528936456901979717658931957736246068034114240044434384170281802566332028926558208 : Int) = (-670989535473806896164450073453603058476666363178177817336547467887075799419309408863474616996653748831207009633939525858960414814756921511407332158289097017 : Int) * 13810864483268173156564866707877234057100814143703383013423070865266352683261528936456901979717658931957736246068034114240044434384170281802566332028926558208 * 1047369649846 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082F01LogY) * q11EdgeS001G006082F01LogP6) / ((1 : Rat) - (q11EdgeS001G006082F01LogY ^ 2))))) + ((q11EdgeS001G006082F01LogUp - q11EdgeS001G006082F01LogDown) / q11EdgeS001G006082F01LogDown)) = N3.frac (-670989535473806896164450073453603058476666363178177817336547467887075799419309408863474616996653748831207009633939525858960414814756921511407332158289097017) (13810864483268173156564866707877234057100814143703383013423070865266352683261528936456901979717658931957736246068034114240044434384170281802566332028926558208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G006082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13810864483268173156564866707877234057100814143703383013423070865266352683261528936456901979717658931957736246068034114240044434384170281802566332028926558208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6585533372530066087992127756060235050726325103618327624045882637627769796019329517582369794710950342158191798242585236663839547340474263097079435362304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-670989535473806896164450073453603058476666363178177817336547467887075799419309408863474616996653748831207009633939525858960414814756921511407332158289097017 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 13810864483268173156564866707877234057100814143703383013423070865266352683261528936456901979717658931957736246068034114240044434384170281802566332028926558208) * (6585533372530066087992127756060235050726325103618327624045882637627769796019329517582369794710950342158191798242585236663839547340474263097079435362304000000000000000000000 : Int) = (17939022815331208171076178034404571256619389630658899485770546661553020523881232213575026539361323332472260087339449088607680677493123393689566351879806723726535146335938163 : Int) * 13810864483268173156564866707877234057100814143703383013423070865266352683261528936456901979717658931957736246068034114240044434384170281802566332028926558208 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082F01LogY) * q11EdgeS001G006082F01LogP6) / ((1 : Rat) - (q11EdgeS001G006082F01LogY ^ 2))))) + ((q11EdgeS001G006082F01LogUp - q11EdgeS001G006082F01LogDown) / q11EdgeS001G006082F01LogDown)) + ((q11EdgeS001G006082F01LogK : Rat) * L2.hi)) = N3.frac (17939022815331208171076178034404571256619389630658899485770546661553020523881232213575026539361323332472260087339449088607680677493123393689566351879806723726535146335938163) (6585533372530066087992127756060235050726325103618327624045882637627769796019329517582369794710950342158191798242585236663839547340474263097079435362304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6585533372530066087992127756060235050726325103618327624045882637627769796019329517582369794710950342158191798242585236663839547340474263097079435362304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2995074667552 : Int) * 6585533372530066087992127756060235050726325103618327624045882637627769796019329517582369794710950342158191798242585236663839547340474263097079435362304000000000000000000000 ≤ (17939022815324920483219905666700091086513895804477888392959664583876792615272528476640845856218826180085058805145037228724121863861042017636316985381879213691396889629645197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5616501225271755183363421099236001370405535858897562841948425312493695367733268230439941747900170666837451572606780339404257783340816800858685746886931843954604338810191872 rfl
  have hInt115 : (17939022815324920483219905666700091086513895804477888392959664583876792615272528476640845856218826180085058805145037228724121863861042017636316985381879213691396889629645197 : Int) * 1099511627776 < ((2995074667552 : Int)+1) * 6585533372530066087992127756060235050726325103618327624045882637627769796019329517582369794710950342158191798242585236663839547340474263097079435362304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 969032147258310904628706656824233680320789244720764782097457325134074428286061287142428046810779675320740225635804897259581763999657462238393688475372156045395661189808127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082F01LogY) * q11EdgeS001G006082F01LogP6) / ((1 : Rat) - (q11EdgeS001G006082F01LogY ^ 2))))) + ((q11EdgeS001G006082F01LogK : Rat) * L2.lo))) = N3.frac (2995074667552) 1099511627776 := root129_rdn_cert (2995074667552 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6585533372530066087992127756060235050726325103618327624045882637627769796019329517582369794710950342158191798242585236663839547340474263097079435362304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2995074667554 : Int)-1) * 6585533372530066087992127756060235050726325103618327624045882637627769796019329517582369794710950342158191798242585236663839547340474263097079435362304000000000000000000000 < (17939022815331208171076178034404571256619389630658899485770546661553020523881232213575026539361323332472260087339449088607680677493123393689566351879806723726535146335938163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5944353762539108041733897703780656784281123033284799770076761968781934809549033407760298935885626339211369125895580099181630795202539949938683400710067432301731728209215487 rfl
  have hInt119 : (17939022815331208171076178034404571256619389630658899485770546661553020523881232213575026539361323332472260087339449088607680677493123393689566351879806723726535146335938163 : Int) * 1099511627776 ≤ (2995074667554 : Int) * 6585533372530066087992127756060235050726325103618327624045882637627769796019329517582369794710950342158191798242585236663839547340474263097079435362304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 641179609990958046258230052279578266445202070333527853969120668845834986470296109822070858825324002946822672347005137482208752137934313158396034652236567698268271790784512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082F01LogY) * q11EdgeS001G006082F01LogP6) / ((1 : Rat) - (q11EdgeS001G006082F01LogY ^ 2))))) + ((q11EdgeS001G006082F01LogUp - q11EdgeS001G006082F01LogDown) / q11EdgeS001G006082F01LogDown)) + ((q11EdgeS001G006082F01LogK : Rat) * L2.hi))) = N3.frac (2995074667554) 1099511627776 := root129_rup_cert (2995074667554 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G006082F01LogPositive.lo = N3.frac (93596083361) (34359738368) := rfl
  have hBridge122 : q11EdgeS001G006082F01LogPositive.hi = N3.frac (1497537333777) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2995074667552 : Int) * 34359738368 = (93596083361 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082F01LogY) * q11EdgeS001G006082F01LogP6) / ((1 : Rat) - (q11EdgeS001G006082F01LogY ^ 2))))) + ((q11EdgeS001G006082F01LogK : Rat) * L2.lo))) = q11EdgeS001G006082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2995074667554 : Int) * 549755813888 = (1497537333777 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G006082F01LogY * q11EdgeS001G006082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082F01LogY) * q11EdgeS001G006082F01LogP6) / ((1 : Rat) - (q11EdgeS001G006082F01LogY ^ 2))))) + ((q11EdgeS001G006082F01LogUp - q11EdgeS001G006082F01LogDown) / q11EdgeS001G006082F01LogDown)) + ((q11EdgeS001G006082F01LogK : Rat) * L2.hi))) = q11EdgeS001G006082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G006082F01LogValue : QI := ⟨((93596083361 : Rat) / 34359738368), ((1497537333777 : Rat) / 549755813888)⟩
theorem q11EdgeS001G006082F01LogValue_exact : logI q11EdgeS001G006082F01LogArgument = q11EdgeS001G006082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G006082F01LogArgument q11EdgeS001G006082F01LogK q11EdgeS001G006082F01LogPositive q11EdgeS001G006082F01LogValue q11EdgeS001G006082F01LogK_exact q11EdgeS001G006082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F01LogArgument = N3.frac (382001638549317807097485193906267828894582121) (25063694290973776644765473509653828025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25063694290973776644765473509653828025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25063694290973776644765473509653828024999999 rfl
  have hInt7 : (0 : Int) * 25063694290973776644765473509653828025000000 < (382001638549317807097485193906267828894582121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382001638549317807097485193906267828894582120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G006082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082F01LogPositive.lo = N3.frac (93596083361) (34359738368) := rfl
  have hBridge10 : q11EdgeS001G006082F01LogPositive.hi = N3.frac (1497537333777) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G006082F01LogValue.lo = N3.frac (93596083361) (34359738368) := rfl
  have hBridge12 : q11EdgeS001G006082F01LogValue.hi = N3.frac (1497537333777) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (93596083361 : Int) * 34359738368 = (93596083361 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS001G006082F01LogPositive.lo = q11EdgeS001G006082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1497537333777 : Int) * 549755813888 = (1497537333777 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G006082F01LogPositive.hi = q11EdgeS001G006082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G006082F01AtanMagnitude : Rat := ((19540591986272207137261 : Rat) / 408538095350000000000)
def q11EdgeS001G006082F01AtanReduced : Rat := ((408538095350000000000 : Rat) / 19540591986272207137261)
def q11EdgeS001G006082F01AtanRatio : Rat := ((408538095350000000000 : Rat) / 19540591986272207137261)
def q11EdgeS001G006082F01AtanDown : Rat := ((5746913739 : Rat) / 274877906944)
def q11EdgeS001G006082F01AtanUp : Rat := ((22987654957 : Rat) / 1099511627776)
def q11EdgeS001G006082F01AtanIndex : Nat := 0
theorem q11EdgeS001G006082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G006082F01AtanArgument = q11EdgeS001G006082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G006082F01AtanArgument = N3.frac (19540591986272207137261) (408538095350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt5 : (0 : Int) * 408538095350000000000 ≤ (19540591986272207137261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19540591986272207137261 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G006082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G006082F01AtanMagnitude = N3.frac (19540591986272207137261) (408538095350000000000) := rfl
  have hInt8 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19540591986272207137261 : Int) * 408538095350000000000 = (19540591986272207137261 : Int) * 408538095350000000000 := rfl
  have hBridge11 : q11EdgeS001G006082F01AtanArgument = q11EdgeS001G006082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G006082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G006082F01AtanMagnitude = q11EdgeS001G006082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G006082F01AtanMagnitude = N3.frac (19540591986272207137261) (408538095350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt5 : (1 : Int) * 408538095350000000000 < (19540591986272207137261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19132053890922207137260 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G006082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19540591986272207137261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19540591986272207137261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 408538095350000000000 * (19540591986272207137261 : Int) = (408538095350000000000 : Int) * 1 * (19540591986272207137261 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G006082F01AtanMagnitude) = N3.frac (408538095350000000000) (19540591986272207137261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G006082F01AtanReduced = N3.frac (408538095350000000000) (19540591986272207137261) := rfl
  have hInt14 : (19540591986272207137261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19540591986272207137261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (408538095350000000000 : Int) * 19540591986272207137261 = (408538095350000000000 : Int) * 19540591986272207137261 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G006082F01AtanMagnitude) = q11EdgeS001G006082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G006082F01AtanIndex_exact : atIdx q11EdgeS001G006082F01AtanReduced = q11EdgeS001G006082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G006082F01AtanReduced = N3.frac (408538095350000000000) (19540591986272207137261) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19540591986272207137261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19540591986272207137260 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (408538095350000000000 : Int) * 8 < (1 : Int) * 19540591986272207137261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16272287223472207137260 rfl
  have hBridge13 : q11EdgeS001G006082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G006082F01AtanIndex]
theorem q11EdgeS001G006082F01AtanRatio_exact : (q11EdgeS001G006082F01AtanReduced - (q11EdgeS001G006082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G006082F01AtanReduced * ((q11EdgeS001G006082F01AtanIndex : Rat) / 4)) = q11EdgeS001G006082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G006082F01AtanReduced = N3.frac (408538095350000000000) (19540591986272207137261) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G006082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G006082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G006082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G006082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19540591986272207137261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19540591986272207137261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((408538095350000000000 : Int) * 1 - (0 : Int) * 19540591986272207137261) * (19540591986272207137261 : Int) = (408538095350000000000 : Int) * 19540591986272207137261 * 1 := rfl
  have hBridge16 : (q11EdgeS001G006082F01AtanReduced - ((q11EdgeS001G006082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (408538095350000000000) (19540591986272207137261) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19540591986272207137261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (408538095350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19540591986272207137261 * 1 := rfl
  have hBridge22 : (q11EdgeS001G006082F01AtanReduced * ((q11EdgeS001G006082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G006082F01AtanReduced * ((q11EdgeS001G006082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19540591986272207137261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19540591986272207137261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (408538095350000000000 : Int) * 1 * (19540591986272207137261 : Int) = (408538095350000000000 : Int) * 19540591986272207137261 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082F01AtanReduced - ((q11EdgeS001G006082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082F01AtanReduced * ((q11EdgeS001G006082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (408538095350000000000) (19540591986272207137261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G006082F01AtanRatio = N3.frac (408538095350000000000) (19540591986272207137261) := rfl
  have hInt35 : (19540591986272207137261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19540591986272207137261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (408538095350000000000 : Int) * 19540591986272207137261 = (408538095350000000000 : Int) * 19540591986272207137261 := rfl
  have hBridge38 : ((q11EdgeS001G006082F01AtanReduced - ((q11EdgeS001G006082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082F01AtanReduced * ((q11EdgeS001G006082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G006082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G006082F01AtanDown_exact : rdn q11EdgeS001G006082F01AtanRatio = q11EdgeS001G006082F01AtanDown := by
  have hBridge1 : q11EdgeS001G006082F01AtanRatio = N3.frac (408538095350000000000) (19540591986272207137261) := rfl
  have hInt2 : 0 < (19540591986272207137261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22987654956 : Int) * 19540591986272207137261 ≤ (408538095350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10381010077683601084484 rfl
  have hInt4 : (408538095350000000000 : Int) * 1099511627776 < ((22987654956 : Int)+1) * 19540591986272207137261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9159581908588606052776 rfl
  have hBridge5 : (rdn q11EdgeS001G006082F01AtanRatio) = N3.frac (22987654956) 1099511627776 := root129_rdn_cert (22987654956 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082F01AtanDown = N3.frac (5746913739) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22987654956 : Int) * 274877906944 = (5746913739 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G006082F01AtanRatio) = q11EdgeS001G006082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G006082F01AtanUp_exact : rup q11EdgeS001G006082F01AtanRatio = q11EdgeS001G006082F01AtanUp := by
  have hBridge1 : q11EdgeS001G006082F01AtanRatio = N3.frac (408538095350000000000) (19540591986272207137261) := rfl
  have hInt2 : 0 < (19540591986272207137261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22987654957 : Int)-1) * 19540591986272207137261 < (408538095350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10381010077683601084483 rfl
  have hInt4 : (408538095350000000000 : Int) * 1099511627776 ≤ (22987654957 : Int) * 19540591986272207137261 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9159581908588606052777 rfl
  have hBridge5 : (rup q11EdgeS001G006082F01AtanRatio) = N3.frac (22987654957) 1099511627776 := root129_rup_cert (22987654957 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082F01AtanUp = N3.frac (22987654957) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22987654957 : Int) * 1099511627776 = (22987654957 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G006082F01AtanRatio) = q11EdgeS001G006082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G006082F01AtanH0 : Rat := ((135424666822159596215054225378285088626929547734002370804322556786102908572298341259865992782572636351670212566755651 : Rat) / (55 * 2 ^ 380))
def q11EdgeS001G006082F01AtanH1 : Rat := ((1792121671209060848677408750336878617888599044145643950375325356518867485744709622664474038447 : Rat) / (165 * 2 ^ 304))
def q11EdgeS001G006082F01AtanH2 : Rat := ((4743469645242147417295672481818320214202420062630610285214669858323891 : Rat) / (55 * 2 ^ 228))
def q11EdgeS001G006082F01AtanH3 : Rat := ((62777556145829749331655046296386179120979948375 : Rat) / (77 * 2 ^ 152))
def q11EdgeS001G006082F01AtanH4 : Rat := ((830839257827345994969407 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G006082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082F01AtanP1 : Rat := ((33027017523506960121 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G006082F01AtanP2 : Rat := ((1090783886498035817128715409130284334641 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G006082F01AtanP3 : Rat := ((36025338533729655968475601867939922346547956365297005851561 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G006082F01AtanP4 : Rat := ((1189809487043759884197730787461490110559217282490040157250192374190848072598881 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G006082F01AtanP5 : Rat := ((39295858778229085124721557957515050157067378827252401517672220976936528793247088553169108496224601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G006082F01AtanP6 : Rat := ((1297825016469826798643447464319257792187138565506292202243408951946550608098172118560593391482910402747391474766136721 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G006082F01AtanH6_exact : hsum (-q11EdgeS001G006082F01AtanDown ^ 2) 6 0 = q11EdgeS001G006082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G006082F01AtanDown = N3.frac (5746913739) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5746913739 : Int) * (5746913739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (33027017523506960121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F01AtanDown ^ 2) = (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) := pow_two q11EdgeS001G006082F01AtanDown
  have hBridge8 : (q11EdgeS001G006082F01AtanDown ^ 2) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F01AtanDown ^ 2)) = N3.frac (-33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G006082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G006082F01AtanH5_exact : hsum (-q11EdgeS001G006082F01AtanDown ^ 2) 5 1 = q11EdgeS001G006082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G006082F01AtanDown = N3.frac (5746913739) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5746913739 : Int) * (5746913739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (33027017523506960121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F01AtanDown ^ 2) = (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) := pow_two q11EdgeS001G006082F01AtanDown
  have hBridge8 : (q11EdgeS001G006082F01AtanDown ^ 2) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F01AtanDown ^ 2)) = N3.frac (-33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-33027017523506960121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F01AtanDown ^ 2)) * q11EdgeS001G006082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082F01AtanDown ^ 2)) * q11EdgeS001G006082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082F01AtanDown ^ 2)) * q11EdgeS001G006082F01AtanH6)) = q11EdgeS001G006082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F01AtanDown ^ 2) 5 0 q11EdgeS001G006082F01AtanH6 q11EdgeS001G006082F01AtanH5 q11EdgeS001G006082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3caba76a8a58f720 : q11EdgeS001G006082F01AtanH4 = N3.frac (830839257827345994969407) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G006082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F01AtanH4_exact : hsum (-q11EdgeS001G006082F01AtanDown ^ 2) 4 2 = q11EdgeS001G006082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G006082F01AtanDown = N3.frac (5746913739) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5746913739 : Int) * (5746913739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (33027017523506960121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F01AtanDown ^ 2) = (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) := pow_two q11EdgeS001G006082F01AtanDown
  have hBridge8 : (q11EdgeS001G006082F01AtanDown ^ 2) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F01AtanDown ^ 2)) = N3.frac (-33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F01AtanH4 = N3.frac (830839257827345994969407) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3caba76a8a58f720
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-33027017523506960121 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-33027017523506960121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F01AtanDown ^ 2)) * q11EdgeS001G006082F01AtanH5) = N3.frac (-33027017523506960121) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-33027017523506960121 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830839257827345994969407 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082F01AtanDown ^ 2)) * q11EdgeS001G006082F01AtanH5)) = N3.frac (830839257827345994969407) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830839257827345994969407 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830839257827345994969407 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082F01AtanDown ^ 2)) * q11EdgeS001G006082F01AtanH5)) = q11EdgeS001G006082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F01AtanDown ^ 2) 4 1 q11EdgeS001G006082F01AtanH5 q11EdgeS001G006082F01AtanH4 q11EdgeS001G006082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6f72a02883c12dc4 : q11EdgeS001G006082F01AtanH3 = N3.frac (62777556145829749331655046296386179120979948375) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G006082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F01AtanH3_exact : hsum (-q11EdgeS001G006082F01AtanDown ^ 2) 3 3 = q11EdgeS001G006082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G006082F01AtanDown = N3.frac (5746913739) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5746913739 : Int) * (5746913739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (33027017523506960121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F01AtanDown ^ 2) = (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) := pow_two q11EdgeS001G006082F01AtanDown
  have hBridge8 : (q11EdgeS001G006082F01AtanDown ^ 2) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F01AtanDown ^ 2)) = N3.frac (-33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F01AtanH3 = N3.frac (62777556145829749331655046296386179120979948375) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6f72a02883c12dc4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F01AtanH4 = N3.frac (830839257827345994969407) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3caba76a8a58f720
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-33027017523506960121 : Int) * (830839257827345994969407 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-3048904747497919272790908484515268551557583 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F01AtanDown ^ 2)) * q11EdgeS001G006082F01AtanH4) = N3.frac (-3048904747497919272790908484515268551557583) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-3048904747497919272790908484515268551557583 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62777556145829749331655046296386179120979948375 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082F01AtanDown ^ 2)) * q11EdgeS001G006082F01AtanH4)) = N3.frac (62777556145829749331655046296386179120979948375) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62777556145829749331655046296386179120979948375 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62777556145829749331655046296386179120979948375 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082F01AtanDown ^ 2)) * q11EdgeS001G006082F01AtanH4)) = q11EdgeS001G006082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F01AtanDown ^ 2) 3 2 q11EdgeS001G006082F01AtanH4 q11EdgeS001G006082F01AtanH3 q11EdgeS001G006082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e0b1b1671320d7a3 : q11EdgeS001G006082F01AtanH2 = N3.frac (4743469645242147417295672481818320214202420062630610285214669858323891) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G006082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F01AtanH2_exact : hsum (-q11EdgeS001G006082F01AtanDown ^ 2) 2 4 = q11EdgeS001G006082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G006082F01AtanDown = N3.frac (5746913739) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5746913739 : Int) * (5746913739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (33027017523506960121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F01AtanDown ^ 2) = (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) := pow_two q11EdgeS001G006082F01AtanDown
  have hBridge8 : (q11EdgeS001G006082F01AtanDown ^ 2) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F01AtanDown ^ 2)) = N3.frac (-33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F01AtanH2 = N3.frac (4743469645242147417295672481818320214202420062630610285214669858323891) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e0b1b1671320d7a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F01AtanH3 = N3.frac (62777556145829749331655046296386179120979948375) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6f72a02883c12dc4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-33027017523506960121 : Int) * (62777556145829749331655046296386179120979948375 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-296193635273037313144434699426956871543471147306094291913109107625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F01AtanDown ^ 2)) * q11EdgeS001G006082F01AtanH3) = N3.frac (-296193635273037313144434699426956871543471147306094291913109107625) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-296193635273037313144434699426956871543471147306094291913109107625 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4743469645242147417295672481818320214202420062630610285214669858323891 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082F01AtanDown ^ 2)) * q11EdgeS001G006082F01AtanH3)) = N3.frac (4743469645242147417295672481818320214202420062630610285214669858323891) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4743469645242147417295672481818320214202420062630610285214669858323891 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4743469645242147417295672481818320214202420062630610285214669858323891 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082F01AtanDown ^ 2)) * q11EdgeS001G006082F01AtanH3)) = q11EdgeS001G006082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F01AtanDown ^ 2) 2 3 q11EdgeS001G006082F01AtanH3 q11EdgeS001G006082F01AtanH2 q11EdgeS001G006082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7d4d6dee0fd2c00c : q11EdgeS001G006082F01AtanH1 = N3.frac (1792121671209060848677408750336878617888599044145643950375325356518867485744709622664474038447) (((165 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G006082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F01AtanH1_exact : hsum (-q11EdgeS001G006082F01AtanDown ^ 2) 1 5 = q11EdgeS001G006082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G006082F01AtanDown = N3.frac (5746913739) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5746913739 : Int) * (5746913739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (33027017523506960121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F01AtanDown ^ 2) = (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) := pow_two q11EdgeS001G006082F01AtanDown
  have hBridge8 : (q11EdgeS001G006082F01AtanDown ^ 2) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F01AtanDown ^ 2)) = N3.frac (-33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F01AtanH1 = N3.frac (1792121671209060848677408750336878617888599044145643950375325356518867485744709622664474038447) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7d4d6dee0fd2c00c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F01AtanH2 = N3.frac (4743469645242147417295672481818320214202420062630610285214669858323891) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e0b1b1671320d7a3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-33027017523506960121 : Int) * (4743469645242147417295672481818320214202420062630610285214669858323891 : Int) * (((55 * 2 ^ 304 : Nat) : Int) : Int) = (-156662655095635746274485154458054612231047426793316728159412970996019349008892925638550811 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F01AtanDown ^ 2)) * q11EdgeS001G006082F01AtanH2) = N3.frac (-156662655095635746274485154458054612231047426793316728159412970996019349008892925638550811) (((55 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 304 : Nat) : Int) + (-156662655095635746274485154458054612231047426793316728159412970996019349008892925638550811 : Int) * 3) * (((165 * 2 ^ 304 : Nat) : Int) : Int) = (1792121671209060848677408750336878617888599044145643950375325356518867485744709622664474038447 : Int) * 3 * ((55 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082F01AtanDown ^ 2)) * q11EdgeS001G006082F01AtanH2)) = N3.frac (1792121671209060848677408750336878617888599044145643950375325356518867485744709622664474038447) (((165 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (1792121671209060848677408750336878617888599044145643950375325356518867485744709622664474038447 : Int) * ((165 * 2 ^ 304 : Nat) : Int) = (1792121671209060848677408750336878617888599044145643950375325356518867485744709622664474038447 : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082F01AtanDown ^ 2)) * q11EdgeS001G006082F01AtanH2)) = q11EdgeS001G006082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F01AtanDown ^ 2) 1 4 q11EdgeS001G006082F01AtanH2 q11EdgeS001G006082F01AtanH1 q11EdgeS001G006082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0c34b8a17fd98975 : q11EdgeS001G006082F01AtanH0 = N3.frac (135424666822159596215054225378285088626929547734002370804322556786102908572298341259865992782572636351670212566755651) (((55 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G006082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F01AtanH0_exact : hsum (-q11EdgeS001G006082F01AtanDown ^ 2) 0 6 = q11EdgeS001G006082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G006082F01AtanDown = N3.frac (5746913739) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5746913739 : Int) * (5746913739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (33027017523506960121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F01AtanDown ^ 2) = (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) := pow_two q11EdgeS001G006082F01AtanDown
  have hBridge8 : (q11EdgeS001G006082F01AtanDown ^ 2) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F01AtanDown ^ 2)) = N3.frac (-33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F01AtanH0 = N3.frac (135424666822159596215054225378285088626929547734002370804322556786102908572298341259865992782572636351670212566755651) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0c34b8a17fd98975
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F01AtanH1 = N3.frac (1792121671209060848677408750336878617888599044145643950375325356518867485744709622664474038447) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7d4d6dee0fd2c00c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-33027017523506960121 : Int) * (1792121671209060848677408750336878617888599044145643950375325356518867485744709622664474038447 : Int) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (-19729477946426077154974965958583828032056008222602116749701790991760017223320216870547468594261163602571149924029 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F01AtanDown ^ 2)) * q11EdgeS001G006082F01AtanH1) = N3.frac (-19729477946426077154974965958583828032056008222602116749701790991760017223320216870547468594261163602571149924029) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 380 : Nat) : Int) + (-19729477946426077154974965958583828032056008222602116749701790991760017223320216870547468594261163602571149924029 : Int) * 1) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (135424666822159596215054225378285088626929547734002370804322556786102908572298341259865992782572636351670212566755651 : Int) * 1 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082F01AtanDown ^ 2)) * q11EdgeS001G006082F01AtanH1)) = N3.frac (135424666822159596215054225378285088626929547734002370804322556786102908572298341259865992782572636351670212566755651) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (135424666822159596215054225378285088626929547734002370804322556786102908572298341259865992782572636351670212566755651 : Int) * ((55 * 2 ^ 380 : Nat) : Int) = (135424666822159596215054225378285088626929547734002370804322556786102908572298341259865992782572636351670212566755651 : Int) * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082F01AtanDown ^ 2)) * q11EdgeS001G006082F01AtanH1)) = q11EdgeS001G006082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F01AtanDown ^ 2) 0 5 q11EdgeS001G006082F01AtanH1 q11EdgeS001G006082F01AtanH0 q11EdgeS001G006082F01AtanH1_exact hBridge33
theorem q11EdgeS001G006082F01AtanP0_exact : (q11EdgeS001G006082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G006082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G006082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_76e3593ea15794c0 : q11EdgeS001G006082F01AtanP1 = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G006082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F01AtanP1_exact : (q11EdgeS001G006082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G006082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G006082F01AtanP1 = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_76e3593ea15794c0
  have hBridge2 : q11EdgeS001G006082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082F01AtanDown = N3.frac (5746913739) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5746913739 : Int) * (5746913739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (33027017523506960121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F01AtanDown ^ 2) = (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) := pow_two q11EdgeS001G006082F01AtanDown
  have hBridge10 : (q11EdgeS001G006082F01AtanDown ^ 2) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (33027017523506960121 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (33027017523506960121 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F01AtanP0 * (q11EdgeS001G006082F01AtanDown ^ 2)) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33027017523506960121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (33027017523506960121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F01AtanP0 * (q11EdgeS001G006082F01AtanDown ^ 2)) = q11EdgeS001G006082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F01AtanDown ^ 2) 0 q11EdgeS001G006082F01AtanP0 q11EdgeS001G006082F01AtanP1 q11EdgeS001G006082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e86f069d10e7f754 : q11EdgeS001G006082F01AtanP2 = N3.frac (1090783886498035817128715409130284334641) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G006082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F01AtanP2_exact : (q11EdgeS001G006082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G006082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G006082F01AtanP2 = N3.frac (1090783886498035817128715409130284334641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e86f069d10e7f754
  have hBridge2 : q11EdgeS001G006082F01AtanP1 = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_76e3593ea15794c0
  have hBridge3 : q11EdgeS001G006082F01AtanDown = N3.frac (5746913739) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5746913739 : Int) * (5746913739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (33027017523506960121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F01AtanDown ^ 2) = (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) := pow_two q11EdgeS001G006082F01AtanDown
  have hBridge10 : (q11EdgeS001G006082F01AtanDown ^ 2) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33027017523506960121 : Int) * (33027017523506960121 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1090783886498035817128715409130284334641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F01AtanP1 * (q11EdgeS001G006082F01AtanDown ^ 2)) = N3.frac (1090783886498035817128715409130284334641) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1090783886498035817128715409130284334641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1090783886498035817128715409130284334641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F01AtanP1 * (q11EdgeS001G006082F01AtanDown ^ 2)) = q11EdgeS001G006082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F01AtanDown ^ 2) 1 q11EdgeS001G006082F01AtanP1 q11EdgeS001G006082F01AtanP2 q11EdgeS001G006082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fd2c3d9a7ac04e25 : q11EdgeS001G006082F01AtanP3 = N3.frac (36025338533729655968475601867939922346547956365297005851561) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G006082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F01AtanP3_exact : (q11EdgeS001G006082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G006082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G006082F01AtanP3 = N3.frac (36025338533729655968475601867939922346547956365297005851561) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fd2c3d9a7ac04e25
  have hBridge2 : q11EdgeS001G006082F01AtanP2 = N3.frac (1090783886498035817128715409130284334641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e86f069d10e7f754
  have hBridge3 : q11EdgeS001G006082F01AtanDown = N3.frac (5746913739) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5746913739 : Int) * (5746913739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (33027017523506960121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F01AtanDown ^ 2) = (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) := pow_two q11EdgeS001G006082F01AtanDown
  have hBridge10 : (q11EdgeS001G006082F01AtanDown ^ 2) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1090783886498035817128715409130284334641 : Int) * (33027017523506960121 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (36025338533729655968475601867939922346547956365297005851561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F01AtanP2 * (q11EdgeS001G006082F01AtanDown ^ 2)) = N3.frac (36025338533729655968475601867939922346547956365297005851561) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36025338533729655968475601867939922346547956365297005851561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (36025338533729655968475601867939922346547956365297005851561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F01AtanP2 * (q11EdgeS001G006082F01AtanDown ^ 2)) = q11EdgeS001G006082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F01AtanDown ^ 2) 2 q11EdgeS001G006082F01AtanP2 q11EdgeS001G006082F01AtanP3 q11EdgeS001G006082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_93dcd24feda885ba : q11EdgeS001G006082F01AtanP4 = N3.frac (1189809487043759884197730787461490110559217282490040157250192374190848072598881) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G006082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F01AtanP4_exact : (q11EdgeS001G006082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G006082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G006082F01AtanP4 = N3.frac (1189809487043759884197730787461490110559217282490040157250192374190848072598881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_93dcd24feda885ba
  have hBridge2 : q11EdgeS001G006082F01AtanP3 = N3.frac (36025338533729655968475601867939922346547956365297005851561) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fd2c3d9a7ac04e25
  have hBridge3 : q11EdgeS001G006082F01AtanDown = N3.frac (5746913739) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5746913739 : Int) * (5746913739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (33027017523506960121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F01AtanDown ^ 2) = (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) := pow_two q11EdgeS001G006082F01AtanDown
  have hBridge10 : (q11EdgeS001G006082F01AtanDown ^ 2) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36025338533729655968475601867939922346547956365297005851561 : Int) * (33027017523506960121 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1189809487043759884197730787461490110559217282490040157250192374190848072598881 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F01AtanP3 * (q11EdgeS001G006082F01AtanDown ^ 2)) = N3.frac (1189809487043759884197730787461490110559217282490040157250192374190848072598881) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1189809487043759884197730787461490110559217282490040157250192374190848072598881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1189809487043759884197730787461490110559217282490040157250192374190848072598881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F01AtanP3 * (q11EdgeS001G006082F01AtanDown ^ 2)) = q11EdgeS001G006082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F01AtanDown ^ 2) 3 q11EdgeS001G006082F01AtanP3 q11EdgeS001G006082F01AtanP4 q11EdgeS001G006082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e94b6563b09ac79e : q11EdgeS001G006082F01AtanP5 = N3.frac (39295858778229085124721557957515050157067378827252401517672220976936528793247088553169108496224601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G006082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F01AtanP5_exact : (q11EdgeS001G006082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G006082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G006082F01AtanP5 = N3.frac (39295858778229085124721557957515050157067378827252401517672220976936528793247088553169108496224601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e94b6563b09ac79e
  have hBridge2 : q11EdgeS001G006082F01AtanP4 = N3.frac (1189809487043759884197730787461490110559217282490040157250192374190848072598881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_93dcd24feda885ba
  have hBridge3 : q11EdgeS001G006082F01AtanDown = N3.frac (5746913739) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5746913739 : Int) * (5746913739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (33027017523506960121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F01AtanDown ^ 2) = (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) := pow_two q11EdgeS001G006082F01AtanDown
  have hBridge10 : (q11EdgeS001G006082F01AtanDown ^ 2) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1189809487043759884197730787461490110559217282490040157250192374190848072598881 : Int) * (33027017523506960121 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (39295858778229085124721557957515050157067378827252401517672220976936528793247088553169108496224601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F01AtanP4 * (q11EdgeS001G006082F01AtanDown ^ 2)) = N3.frac (39295858778229085124721557957515050157067378827252401517672220976936528793247088553169108496224601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39295858778229085124721557957515050157067378827252401517672220976936528793247088553169108496224601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (39295858778229085124721557957515050157067378827252401517672220976936528793247088553169108496224601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F01AtanP4 * (q11EdgeS001G006082F01AtanDown ^ 2)) = q11EdgeS001G006082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F01AtanDown ^ 2) 4 q11EdgeS001G006082F01AtanP4 q11EdgeS001G006082F01AtanP5 q11EdgeS001G006082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a2e9bec5adc5c11f : q11EdgeS001G006082F01AtanP6 = N3.frac (1297825016469826798643447464319257792187138565506292202243408951946550608098172118560593391482910402747391474766136721) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G006082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F01AtanP6_exact : (q11EdgeS001G006082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G006082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G006082F01AtanP6 = N3.frac (1297825016469826798643447464319257792187138565506292202243408951946550608098172118560593391482910402747391474766136721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a2e9bec5adc5c11f
  have hBridge2 : q11EdgeS001G006082F01AtanP5 = N3.frac (39295858778229085124721557957515050157067378827252401517672220976936528793247088553169108496224601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e94b6563b09ac79e
  have hBridge3 : q11EdgeS001G006082F01AtanDown = N3.frac (5746913739) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5746913739 : Int) * (5746913739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (33027017523506960121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F01AtanDown ^ 2) = (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanDown) := pow_two q11EdgeS001G006082F01AtanDown
  have hBridge10 : (q11EdgeS001G006082F01AtanDown ^ 2) = N3.frac (33027017523506960121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39295858778229085124721557957515050157067378827252401517672220976936528793247088553169108496224601 : Int) * (33027017523506960121 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1297825016469826798643447464319257792187138565506292202243408951946550608098172118560593391482910402747391474766136721 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F01AtanP5 * (q11EdgeS001G006082F01AtanDown ^ 2)) = N3.frac (1297825016469826798643447464319257792187138565506292202243408951946550608098172118560593391482910402747391474766136721) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1297825016469826798643447464319257792187138565506292202243408951946550608098172118560593391482910402747391474766136721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1297825016469826798643447464319257792187138565506292202243408951946550608098172118560593391482910402747391474766136721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F01AtanP5 * (q11EdgeS001G006082F01AtanDown ^ 2)) = q11EdgeS001G006082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F01AtanDown ^ 2) 5 q11EdgeS001G006082F01AtanP5 q11EdgeS001G006082F01AtanP6 q11EdgeS001G006082F01AtanP5_exact hBridge19
def q11EdgeS001G006082F01AtanSeries : QI := ⟨((764461251353098704893238398545279224787644020902023578086751501138623611292464564790981108295113891743151106551573929319045505469163740170332787852307 : Rat) / (715 * 2 ^ 494)), ((764461251386358844917825803582792800616487294021498522789505513660037137643252952103145291739687595124796614528840054079246296586804231663583598590957 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS001G006082F01AtanShifted : QI := ⟨((764461251353098704893238398545279224787644020902023578086751501138623611292464564790981108295113891743151106551573929319045505469163740170332787852307 : Rat) / (715 * 2 ^ 494)), ((764461251386358844917825803582792800616487294021498522789505513660037137643252952103145291739687595124796614528840054079246296586804231663583598590957 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS001G006082F01AtanPositive : QI := ⟨((1081074145195101794917531489562459237978612862739414371833870037376165871595907876525635651466886453833483459032708916617077357649610753532456351888877109958230735751 : Rat) / (13637542724609375 * 2 ^ 494)), ((1081074145195736181747049558992342472490925013529451605493540018413536560007159547669680702225784541737380328182694867607535867132735074846977784878541527546990888057 : Rat) / (13637542724609375 * 2 ^ 494))⟩
def q11EdgeS001G006082F01AtanValue : QI := ⟨((1704124519713 : Rat) / 1099511627776), ((1704124519715 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0a43b3975b58cafa : q11EdgeS001G006082F01AtanSeries.lo = N3.frac (764461251353098704893238398545279224787644020902023578086751501138623611292464564790981108295113891743151106551573929319045505469163740170332787852307) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G006082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d1caff62641adaba : q11EdgeS001G006082F01AtanSeries.hi = N3.frac (764461251386358844917825803582792800616487294021498522789505513660037137643252952103145291739687595124796614528840054079246296586804231663583598590957) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G006082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F01AtanSeries_exact : atser q11EdgeS001G006082F01AtanRatio = q11EdgeS001G006082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G006082F01AtanRatio q11EdgeS001G006082F01AtanDown q11EdgeS001G006082F01AtanUp q11EdgeS001G006082F01AtanH0 q11EdgeS001G006082F01AtanP6 q11EdgeS001G006082F01AtanSeries
    q11EdgeS001G006082F01AtanDown_exact q11EdgeS001G006082F01AtanUp_exact q11EdgeS001G006082F01AtanH0_exact q11EdgeS001G006082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F01AtanDown = N3.frac (5746913739) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G006082F01AtanUp = N3.frac (22987654957) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G006082F01AtanH0 = N3.frac (135424666822159596215054225378285088626929547734002370804322556786102908572298341259865992782572636351670212566755651) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0c34b8a17fd98975
  have hBridge7 : q11EdgeS001G006082F01AtanP6 = N3.frac (1297825016469826798643447464319257792187138565506292202243408951946550608098172118560593391482910402747391474766136721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a2e9bec5adc5c11f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (5746913739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5746913739 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G006082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (5746913739 : Int) * (135424666822159596215054225378285088626929547734002370804322556786102908572298341259865992782572636351670212566755651 : Int) * (((55 * 2 ^ 418 : Nat) : Int) : Int) = (778273878359766453138987526456469048088934063257594542233933782181662489542002212193234443221041523614864380196938505387789089 : Int) * 274877906944 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanH0) = N3.frac (778273878359766453138987526456469048088934063257594542233933782181662489542002212193234443221041523614864380196938505387789089) (((55 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5746913739 : Int) * (1297825016469826798643447464319257792187138565506292202243408951946550608098172118560593391482910402747391474766136721 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (7458488417968348908074414795021054888203073481204862148021213528137222483338190008942611065505743377255007412744982933867309819 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanP6) = N3.frac (7458488417968348908074414795021054888203073481204862148021213528137222483338190008942611065505743377255007412744982933867309819) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7458488417968348908074414795021054888203073481204862148021213528137222483338190008942611065505743377255007412744982933867309819 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (7458488417968348908074414795021054888203073481204862148021213528137222483338190008942611065505743377255007412744982933867309819 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanP6) / (13 : Rat)) = N3.frac (7458488417968348908074414795021054888203073481204862148021213528137222483338190008942611065505743377255007412744982933867309819) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((778273878359766453138987526456469048088934063257594542233933782181662489542002212193234443221041523614864380196938505387789089 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (7458488417968348908074414795021054888203073481204862148021213528137222483338190008942611065505743377255007412744982933867309819 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (764461251353098704893238398545279224787644020902023578086751501138623611292464564790981108295113891743151106551573929319045505469163740170332787852307 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanH0) - ((q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanP6) / (13 : Rat))) = N3.frac (764461251353098704893238398545279224787644020902023578086751501138623611292464564790981108295113891743151106551573929319045505469163740170332787852307) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((778273878359766453138987526456469048088934063257594542233933782181662489542002212193234443221041523614864380196938505387789089 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (7458488417968348908074414795021054888203073481204862148021213528137222483338190008942611065505743377255007412744982933867309819 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (764461251353098704894058832271255743167532206529475894124453839221556146128746898279076202768281092644134793768779561090543556284565688293058191932397 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanH0) + ((q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanP6) / (13 : Rat))) = N3.frac (764461251353098704894058832271255743167532206529475894124453839221556146128746898279076202768281092644134793768779561090543556284565688293058191932397) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22987654957 : Int) * 274877906944 - (5746913739 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G006082F01AtanUp - q11EdgeS001G006082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((764461251353098704894058832271255743167532206529475894124453839221556146128746898279076202768281092644134793768779561090543556284565688293058191932397 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 494 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (764461251386358844917825803582792800616487294021498522789505513660037137643252952103145291739687595124796614528840054079246296586804231663583598590957 : Int) * ((715 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanH0) + ((q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G006082F01AtanUp - q11EdgeS001G006082F01AtanDown)) = N3.frac (764461251386358844917825803582792800616487294021498522789505513660037137643252952103145291739687595124796614528840054079246296586804231663583598590957) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G006082F01AtanSeries.lo = N3.frac (764461251353098704893238398545279224787644020902023578086751501138623611292464564790981108295113891743151106551573929319045505469163740170332787852307) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0a43b3975b58cafa
  have hBridge52 : q11EdgeS001G006082F01AtanSeries.hi = N3.frac (764461251386358844917825803582792800616487294021498522789505513660037137643252952103145291739687595124796614528840054079246296586804231663583598590957) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d1caff62641adaba
  have hInt53 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (764461251353098704893238398545279224787644020902023578086751501138623611292464564790981108295113891743151106551573929319045505469163740170332787852307 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (764461251353098704893238398545279224787644020902023578086751501138623611292464564790981108295113891743151106551573929319045505469163740170332787852307 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanH0) - ((q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanP6) / (13 : Rat))) = q11EdgeS001G006082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (764461251386358844917825803582792800616487294021498522789505513660037137643252952103145291739687595124796614528840054079246296586804231663583598590957 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (764461251386358844917825803582792800616487294021498522789505513660037137643252952103145291739687595124796614528840054079246296586804231663583598590957 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanH0) + ((q11EdgeS001G006082F01AtanDown * q11EdgeS001G006082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G006082F01AtanUp - q11EdgeS001G006082F01AtanDown)) = q11EdgeS001G006082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0b69c73e8796c1a4 : q11EdgeS001G006082F01AtanShifted.lo = N3.frac (764461251353098704893238398545279224787644020902023578086751501138623611292464564790981108295113891743151106551573929319045505469163740170332787852307) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G006082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c4a8a09ac514f88 : q11EdgeS001G006082F01AtanShifted.hi = N3.frac (764461251386358844917825803582792800616487294021498522789505513660037137643252952103145291739687595124796614528840054079246296586804231663583598590957) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G006082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F01AtanShifted_exact : atanS q11EdgeS001G006082F01AtanReduced = q11EdgeS001G006082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G006082F01AtanReduced q11EdgeS001G006082F01AtanRatio q11EdgeS001G006082F01AtanIndex q11EdgeS001G006082F01AtanSeries q11EdgeS001G006082F01AtanShifted
    q11EdgeS001G006082F01AtanIndex_exact q11EdgeS001G006082F01AtanRatio_exact q11EdgeS001G006082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F01AtanSeries.lo = N3.frac (764461251353098704893238398545279224787644020902023578086751501138623611292464564790981108295113891743151106551573929319045505469163740170332787852307) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0a43b3975b58cafa
  have hBridge5 : q11EdgeS001G006082F01AtanSeries.hi = N3.frac (764461251386358844917825803582792800616487294021498522789505513660037137643252952103145291739687595124796614528840054079246296586804231663583598590957) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d1caff62641adaba
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (764461251353098704893238398545279224787644020902023578086751501138623611292464564790981108295113891743151106551573929319045505469163740170332787852307 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (764461251353098704893238398545279224787644020902023578086751501138623611292464564790981108295113891743151106551573929319045505469163740170332787852307 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G006082F01AtanSeries.lo) = N3.frac (764461251353098704893238398545279224787644020902023578086751501138623611292464564790981108295113891743151106551573929319045505469163740170332787852307) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (764461251386358844917825803582792800616487294021498522789505513660037137643252952103145291739687595124796614528840054079246296586804231663583598590957 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (764461251386358844917825803582792800616487294021498522789505513660037137643252952103145291739687595124796614528840054079246296586804231663583598590957 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G006082F01AtanSeries.hi) = N3.frac (764461251386358844917825803582792800616487294021498522789505513660037137643252952103145291739687595124796614528840054079246296586804231663583598590957) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G006082F01AtanShifted.lo = N3.frac (764461251353098704893238398545279224787644020902023578086751501138623611292464564790981108295113891743151106551573929319045505469163740170332787852307) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0b69c73e8796c1a4
  have hBridge17 : q11EdgeS001G006082F01AtanShifted.hi = N3.frac (764461251386358844917825803582792800616487294021498522789505513660037137643252952103145291739687595124796614528840054079246296586804231663583598590957) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3c4a8a09ac514f88
  have hInt18 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (764461251353098704893238398545279224787644020902023578086751501138623611292464564790981108295113891743151106551573929319045505469163740170332787852307 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (764461251353098704893238398545279224787644020902023578086751501138623611292464564790981108295113891743151106551573929319045505469163740170332787852307 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G006082F01AtanSeries.lo) = q11EdgeS001G006082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (764461251386358844917825803582792800616487294021498522789505513660037137643252952103145291739687595124796614528840054079246296586804231663583598590957 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (764461251386358844917825803582792800616487294021498522789505513660037137643252952103145291739687595124796614528840054079246296586804231663583598590957 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G006082F01AtanSeries.hi) = q11EdgeS001G006082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G006082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_180f262bee628d05 : q11EdgeS001G006082F01AtanPositive.lo = N3.frac (1081074145195101794917531489562459237978612862739414371833870037376165871595907876525635651466886453833483459032708916617077357649610753532456351888877109958230735751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G006082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fb1fc9704cd70d6c : q11EdgeS001G006082F01AtanPositive.hi = N3.frac (1081074145195736181747049558992342472490925013529451605493540018413536560007159547669680702225784541737380328182694867607535867132735074846977784878541527546990888057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G006082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F01AtanPositive_exact : atanP q11EdgeS001G006082F01AtanMagnitude = q11EdgeS001G006082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G006082F01AtanMagnitude q11EdgeS001G006082F01AtanReduced q11EdgeS001G006082F01AtanShifted q11EdgeS001G006082F01AtanPositive
    q11EdgeS001G006082F01AtanReduced_exact q11EdgeS001G006082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F01AtanMagnitude = N3.frac (19540591986272207137261) (408538095350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt7 : (1 : Int) * 408538095350000000000 < (19540591986272207137261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19132053890922207137260 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G006082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G006082F01AtanShifted.lo = N3.frac (764461251353098704893238398545279224787644020902023578086751501138623611292464564790981108295113891743151106551573929319045505469163740170332787852307) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0b69c73e8796c1a4
  have hBridge24 : q11EdgeS001G006082F01AtanShifted.hi = N3.frac (764461251386358844917825803582792800616487294021498522789505513660037137643252952103145291739687595124796614528840054079246296586804231663583598590957) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3c4a8a09ac514f88
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (764461251386358844917825803582792800616487294021498522789505513660037137643252952103145291739687595124796614528840054079246296586804231663583598590957 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1081074145195101794917531489562459237978612862739414371833870037376165871595907876525635651466886453833483459032708916617077357649610753532456351888877109958230735751 : Int) * 100000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082F01AtanShifted.hi) = N3.frac (1081074145195101794917531489562459237978612862739414371833870037376165871595907876525635651466886453833483459032708916617077357649610753532456351888877109958230735751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (764461251353098704893238398545279224787644020902023578086751501138623611292464564790981108295113891743151106551573929319045505469163740170332787852307 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1081074145195736181747049558992342472490925013529451605493540018413536560007159547669680702225784541737380328182694867607535867132735074846977784878541527546990888057 : Int) * 200000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082F01AtanShifted.lo) = N3.frac (1081074145195736181747049558992342472490925013529451605493540018413536560007159547669680702225784541737380328182694867607535867132735074846977784878541527546990888057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G006082F01AtanPositive.lo = N3.frac (1081074145195101794917531489562459237978612862739414371833870037376165871595907876525635651466886453833483459032708916617077357649610753532456351888877109958230735751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_180f262bee628d05
  have hBridge46 : q11EdgeS001G006082F01AtanPositive.hi = N3.frac (1081074145195736181747049558992342472490925013529451605493540018413536560007159547669680702225784541737380328182694867607535867132735074846977784878541527546990888057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fb1fc9704cd70d6c
  have hInt47 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (1081074145195101794917531489562459237978612862739414371833870037376165871595907876525635651466886453833483459032708916617077357649610753532456351888877109958230735751 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1081074145195101794917531489562459237978612862739414371833870037376165871595907876525635651466886453833483459032708916617077357649610753532456351888877109958230735751 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082F01AtanShifted.hi) = q11EdgeS001G006082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (1081074145195736181747049558992342472490925013529451605493540018413536560007159547669680702225784541737380328182694867607535867132735074846977784878541527546990888057 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1081074145195736181747049558992342472490925013529451605493540018413536560007159547669680702225784541737380328182694867607535867132735074846977784878541527546990888057 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082F01AtanShifted.lo) = q11EdgeS001G006082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G006082F01AtanValue_exact : atanI q11EdgeS001G006082F01AtanArgument = q11EdgeS001G006082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G006082F01AtanArgument q11EdgeS001G006082F01AtanMagnitude q11EdgeS001G006082F01AtanPositive q11EdgeS001G006082F01AtanValue
    q11EdgeS001G006082F01AtanMagnitude_exact q11EdgeS001G006082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F01AtanArgument = N3.frac (19540591986272207137261) (408538095350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt7 : (0 : Int) * 408538095350000000000 ≤ (19540591986272207137261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19540591986272207137261 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G006082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082F01AtanPositive.lo = N3.frac (1081074145195101794917531489562459237978612862739414371833870037376165871595907876525635651466886453833483459032708916617077357649610753532456351888877109958230735751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_180f262bee628d05
  have hBridge10 : q11EdgeS001G006082F01AtanPositive.hi = N3.frac (1081074145195736181747049558992342472490925013529451605493540018413536560007159547669680702225784541737380328182694867607535867132735074846977784878541527546990888057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fb1fc9704cd70d6c
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1704124519713 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) ≤ (1081074145195101794917531489562459237978612862739414371833870037376165871595907876525635651466886453833483459032708916617077357649610753532456351888877109958230735751 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 334172658158267037812217035245848158184976777493805230191915635412757571115159937280966920886180375115134298839039369524458601995313384642948053400815634576127819776 rfl
  have hInt13 : (1081074145195101794917531489562459237978612862739414371833870037376165871595907876525635651466886453833483459032708916617077357649610753532456351888877109958230735751 : Int) * 1099511627776 < ((1704124519713 : Int)+1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 363343033552962476387108595786062438255725620007899261328177247753536426777381443464663974017068612190889531083399922778743055070527591605176157799184365423872180223 rfl
  have hBridge14 : (rdn q11EdgeS001G006082F01AtanPositive.lo) = N3.frac (1704124519713) 1099511627776 := root129_rdn_cert (1704124519713 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1704124519715 : Int)-1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) < (1081074145195736181747049558992342472490925013529451605493540018413536560007159547669680702225784541737380328182694867607535867132735074846977784878541527546990888057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 334172662010105848068790880458211990321677564783899192034321454411487826411840485527916773290513840540240929966995283602011875634185261300853809205495658191867871231 rfl
  have hInt17 : (1081074145195736181747049558992342472490925013529451605493540018413536560007159547669680702225784541737380328182694867607535867132735074846977784878541527546990888057 : Int) * 1099511627776 ≤ (1704124519715 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 363343029701123666130534750573698606119024832717805299485771428754806171480700895217714121612735146765782899955444008701189781431655714947270401994504341808132128768 rfl
  have hBridge18 : (rup q11EdgeS001G006082F01AtanPositive.hi) = N3.frac (1704124519715) 1099511627776 := root129_rup_cert (1704124519715 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G006082F01AtanValue.lo = N3.frac (1704124519713) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G006082F01AtanValue.hi = N3.frac (1704124519715) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1704124519713 : Int) * 1099511627776 = (1704124519713 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G006082F01AtanPositive.lo) = q11EdgeS001G006082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1704124519715 : Int) * 1099511627776 = (1704124519715 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G006082F01AtanPositive.hi) = q11EdgeS001G006082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G006082F01 : EV := ⟨⟨((1692616712505 : Rat) / 1099511627776), ((846308356255 : Rat) / 549755813888)⟩, ⟨((93596083361 : Rat) / 68719476736), ((1497537333777 : Rat) / 1099511627776)⟩, ⟨((1704124519713 : Rat) / 1099511627776), ((1704124519715 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G006082F01AtU_exact : edge q11EdgeS001G006082F01U q11EdgeS001G006082Y = q11EdgeS001G006082F01 := by
  refine q11Edge082_exact q11EdgeS001G006082F01U q11EdgeS001G006082Y q11EdgeS001G006082F01LogArgument q11EdgeS001G006082F01AtanArgument q11EdgeS001G006082F01LogValue q11EdgeS001G006082F01AtanValue q11EdgeS001G006082F01
    q11EdgeS001G006082F01LogArgument_exact q11EdgeS001G006082F01AtanArgument_exact q11EdgeS001G006082F01LogValue_exact q11EdgeS001G006082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F01U = N3.frac (19540591986272207137261) (5006365377294567445000) := rfl
  have hBridge5 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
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
  have hInt17 : 0 < (5006365377294567445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5006365377294567444999 rfl
  have hInt18 : (0 : Int) * 5006365377294567445000 ≤ (19540591986272207137261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19540591986272207137261 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G006082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001273075458913489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001273075458913488 rfl
  have hInt22 : (0 : Int) * 1001273075458913489 ≤ (81707619070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81707619070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G006082F01LogValue.lo = N3.frac (93596083361) (34359738368) := rfl
  have hBridge25 : q11EdgeS001G006082F01LogValue.hi = N3.frac (1497537333777) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (93596083361 : Int) * (68719476736 : Int) = (93596083361 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F01LogValue.lo) = N3.frac (93596083361) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1497537333777 : Int) * (1099511627776 : Int) = (1497537333777 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F01LogValue.hi) = N3.frac (1497537333777) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G006082F01AtanValue.lo = N3.frac (1704124519713) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G006082F01AtanValue.hi = N3.frac (1704124519715) (1099511627776) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((93596083361 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (24876606625 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F01LogValue.lo) - (1 : Rat)) = N3.frac (24876606625) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2752278472615279121246883676160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19540591986272207137261 : Int) * (24876606625 : Int) * (2752278472615279121246883676160 : Int) = (3888828960496968776993274215633 : Int) * 5006365377294567445000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS001G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F01LogValue.lo) - (1 : Rat))) = N3.frac (3888828960496968776993274215633) (2752278472615279121246883676160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81707619070000000 : Int) * (1704124519713 : Int) * (8600870226922747253896511488 : Int) = (1087812164879347732241484375 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G006082Y * q11EdgeS001G006082F01AtanValue.lo) = N3.frac (1087812164879347732241484375) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2752278472615279121246883676160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2752278472615279121246883676160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3888828960496968776993274215633 : Int) * 8600870226922747253896511488 + (1087812164879347732241484375 : Int) * 2752278472615279121246883676160) * (2752278472615279121246883676160 : Int) = (4236928853258360051310549215633 : Int) * 2752278472615279121246883676160 * 8600870226922747253896511488 := rfl
  have hBridge57 : ((q11EdgeS001G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F01AtanValue.lo)) = N3.frac (4236928853258360051310549215633) (2752278472615279121246883676160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1497537333777 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (398025706001 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F01LogValue.hi) - (1 : Rat)) = N3.frac (398025706001) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19540591986272207137261 : Int) * (398025706001 : Int) * (5504556945230558242493767352320000 : Int) = (7777657921013478145972820638403261 : Int) * 5006365377294567445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F01LogValue.hi) - (1 : Rat))) = N3.frac (7777657921013478145972820638403261) (5504556945230558242493767352320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (81707619070000000 : Int) * (1704124519715 : Int) * (8600870226922747253896511488 : Int) = (1087812164880624413789453125 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G006082Y * q11EdgeS001G006082F01AtanValue.hi) = N3.frac (1087812164880624413789453125) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7777657921013478145972820638403261 : Int) * 8600870226922747253896511488 + (1087812164880624413789453125 : Int) * 5504556945230558242493767352320000) * (5504556945230558242493767352320000 : Int) = (8473857706537077770798070638403261 : Int) * 5504556945230558242493767352320000 * 8600870226922747253896511488 := rfl
  have hBridge77 : ((q11EdgeS001G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F01AtanValue.hi)) = N3.frac (8473857706537077770798070638403261) (5504556945230558242493767352320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2752278472615279121246883676160 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1692616712505 : Int) * 2752278472615279121246883676160 ≤ (4236928853258360051310549215633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 844085658887305743111613841408 rfl
  have hInt80 : (4236928853258360051310549215633 : Int) * 1099511627776 < ((1692616712505 : Int)+1) * 2752278472615279121246883676160 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1908192813727973378135269834751 rfl
  have hBridge81 : (rdn ((q11EdgeS001G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F01AtanValue.lo))) = N3.frac (1692616712505) 1099511627776 := root129_rdn_cert (1692616712505 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5504556945230558242493767352320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1692616712510 : Int)-1) * 5504556945230558242493767352320000 < (8473857706537077770798070638403261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2053436411838764424849445445697535 rfl
  have hInt84 : (8473857706537077770798070638403261 : Int) * 1099511627776 ≤ (1692616712510 : Int) * 5504556945230558242493767352320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3451120533391793817644321906622464 rfl
  have hBridge85 : (rup ((q11EdgeS001G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F01AtanValue.hi))) = N3.frac (1692616712510) 1099511627776 := root129_rup_cert (1692616712510 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G006082F01.g.lo = N3.frac (1692616712505) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1692616712505 : Int) * 1099511627776 = (1692616712505 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F01AtanValue.lo))) = q11EdgeS001G006082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G006082F01.g.hi = N3.frac (846308356255) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1692616712510 : Int) * 549755813888 = (846308356255 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F01AtanValue.hi))) = q11EdgeS001G006082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G006082F01.l.lo = N3.frac (93596083361) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (93596083361 : Int) * 68719476736 = (93596083361 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F01LogValue.lo) = q11EdgeS001G006082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G006082F01.l.hi = N3.frac (1497537333777) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1497537333777 : Int) * 1099511627776 = (1497537333777 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F01LogValue.hi) = q11EdgeS001G006082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G006082F01.a.lo = N3.frac (1704124519713) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1704124519713 : Int) * 1099511627776 = (1704124519713 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G006082F01AtanValue.lo = q11EdgeS001G006082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G006082F01.a.hi = N3.frac (1704124519715) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1704124519715 : Int) * 1099511627776 = (1704124519715 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G006082F01AtanValue.hi = q11EdgeS001G006082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G006082F01_exact : edge (q11EdgeS001G006082X + frequencyEdge 1) q11EdgeS001G006082Y = q11EdgeS001G006082F01 := by
  rw [q11EdgeS001G006082F01U_exact]
  exact q11EdgeS001G006082F01AtU_exact

end Li2Lean.P0.Q11Data
end
