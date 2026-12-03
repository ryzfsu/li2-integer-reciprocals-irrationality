/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G025.Coordinates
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
def q11EdgeS004G025082F00U : Rat := ((14864398265060292438909 : Rat) / 5950252330075164205000)
def q11EdgeS004G025082F00LogArgument : Rat := ((245866427003063274910829251363959595497110281 : Rat) / 35405502791564920871873344957713282025000000)
def q11EdgeS004G025082F00AtanArgument : Rat := ((14864398265060292438909 : Rat) / 4991602069550000000000)
theorem q11EdgeS004G025082F00U_exact : q11EdgeS004G025082X + frequencyEdge 0 = q11EdgeS004G025082F00U := by
  have hBridge1 : q11EdgeS004G025082X = N3.frac (11889272100022710336409) (5950252330075164205000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11889272100022710336409 : Int) * 2 + (1 : Int) * 5950252330075164205000) * (5950252330075164205000 : Int) = (14864398265060292438909 : Int) * 5950252330075164205000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G025082X + frequencyEdge 0) = N3.frac (14864398265060292438909) (5950252330075164205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G025082F00U = N3.frac (14864398265060292438909) (5950252330075164205000) := rfl
  have hInt9 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14864398265060292438909 : Int) * 5950252330075164205000 = (14864398265060292438909 : Int) * 5950252330075164205000 := rfl
  have hBridge12 : (q11EdgeS004G025082X + frequencyEdge 0) = q11EdgeS004G025082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G025082F00LogArgument_exact : q11EdgeS004G025082F00U ^ 2 + q11EdgeS004G025082Y ^ 2 = q11EdgeS004G025082F00LogArgument := by
  have hBridge1 : q11EdgeS004G025082F00U = N3.frac (14864398265060292438909) (5950252330075164205000) := rfl
  have hInt2 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14864398265060292438909 : Int) * (14864398265060292438909 : Int) * (35405502791564920871873344957713282025000000 : Int) = (220950335782327431873626751363959595497110281 : Int) * 5950252330075164205000 * 5950252330075164205000 := rfl
  have hBridge6 : (q11EdgeS004G025082F00U * q11EdgeS004G025082F00U) = N3.frac (220950335782327431873626751363959595497110281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F00U ^ 2) = (q11EdgeS004G025082F00U * q11EdgeS004G025082F00U) := pow_two q11EdgeS004G025082F00U
  have hBridge8 : (q11EdgeS004G025082F00U ^ 2) = N3.frac (220950335782327431873626751363959595497110281) (35405502791564920871873344957713282025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
  have hInt10 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1416220111662596834874933798308531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (998320413910000000 : Int) * (998320413910000000 : Int) * (1416220111662596834874933798308531281 : Int) = (996643648829433721488100000000000000 : Int) * 1190050466015032841 * 1190050466015032841 := rfl
  have hBridge14 : (q11EdgeS004G025082Y * q11EdgeS004G025082Y) = N3.frac (996643648829433721488100000000000000) (1416220111662596834874933798308531281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G025082Y ^ 2) = (q11EdgeS004G025082Y * q11EdgeS004G025082Y) := pow_two q11EdgeS004G025082Y
  have hBridge16 : (q11EdgeS004G025082Y ^ 2) = N3.frac (996643648829433721488100000000000000) (1416220111662596834874933798308531281) := hBridge15.trans hBridge14
  have hInt17 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1416220111662596834874933798308531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((220950335782327431873626751363959595497110281 : Int) * 1416220111662596834874933798308531281 + (996643648829433721488100000000000000 : Int) * 35405502791564920871873344957713282025000000) * (35405502791564920871873344957713282025000000 : Int) = (245866427003063274910829251363959595497110281 : Int) * 35405502791564920871873344957713282025000000 * 1416220111662596834874933798308531281 := rfl
  have hBridge21 : ((q11EdgeS004G025082F00U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = N3.frac (245866427003063274910829251363959595497110281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G025082F00LogArgument = N3.frac (245866427003063274910829251363959595497110281) (35405502791564920871873344957713282025000000) := rfl
  have hInt23 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (245866427003063274910829251363959595497110281 : Int) * 35405502791564920871873344957713282025000000 = (245866427003063274910829251363959595497110281 : Int) * 35405502791564920871873344957713282025000000 := rfl
  have hBridge26 : ((q11EdgeS004G025082F00U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = q11EdgeS004G025082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G025082F00AtanArgument_exact : q11EdgeS004G025082F00U / q11EdgeS004G025082Y = q11EdgeS004G025082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G025082F00U = N3.frac (14864398265060292438909) (5950252330075164205000) := rfl
  have hBridge2 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998320413910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14864398265060292438909 : Int) * 1190050466015032841 * (4991602069550000000000 : Int) = (14864398265060292438909 : Int) * 5950252330075164205000 * (998320413910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G025082F00U / q11EdgeS004G025082Y) = N3.frac (14864398265060292438909) (4991602069550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G025082F00AtanArgument = N3.frac (14864398265060292438909) (4991602069550000000000) := rfl
  have hInt10 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14864398265060292438909 : Int) * 4991602069550000000000 = (14864398265060292438909 : Int) * 4991602069550000000000 := rfl
  have hBridge13 : (q11EdgeS004G025082F00U / q11EdgeS004G025082Y) = q11EdgeS004G025082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G025082F00LogK : Int := 3
def q11EdgeS004G025082F00LogDown : Rat := ((477208650589 : Rat) / 549755813888)
def q11EdgeS004G025082F00LogUp : Rat := ((954417301179 : Rat) / 1099511627776)
def q11EdgeS004G025082F00LogY : Rat := ((-72547163299 : Rat) / 1026964464477)
theorem q11EdgeS004G025082F00LogK_exact : logRed q11EdgeS004G025082F00LogArgument = q11EdgeS004G025082F00LogK := by
  have hBridge1 : q11EdgeS004G025082F00LogArgument = N3.frac (245866427003063274910829251363959595497110281) (35405502791564920871873344957713282025000000) := rfl
  have hInt2 : (35405502791564920871873344957713282025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-13987840896570961328815254793476877760623879 : Int) * 245866427003063274910829251363959595497110281 + (97135761154804875344340725505769650257933369 : Int) * 35405502791564920871873344957713282025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G025082F00LogArgument.num = (245866427003063274910829251363959595497110281 : Int) ∧ q11EdgeS004G025082F00LogArgument.den = (35405502791564920871873344957713282025000000 : Nat) := N3.canonical hInt2 (-13987840896570961328815254793476877760623879) (97135761154804875344340725505769650257933369) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 245866427003063274910829251363959595497110281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (245866427003063274910829251363959595497110281 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 245866427003063274910829251363959595497110281 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 35405502791564920871873344957713282025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (35405502791564920871873344957713282025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 35405502791564920871873344957713282025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (283244022332519366974986759661706256200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (245866427003063274910829251363959595497110281 : Int) * 1 * (283244022332519366974986759661706256200000000 : Int) = (245866427003063274910829251363959595497110281 : Int) * 35405502791564920871873344957713282025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G025082F00LogArgument / pow2z (3 : Int)) = N3.frac (245866427003063274910829251363959595497110281) (283244022332519366974986759661706256200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (283244022332519366974986759661706256200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283244022332519366974986759661706256199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (245866427003063274910829251363959595497110281 : Int) * 3 ≤ (4 : Int) * 283244022332519366974986759661706256200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 395376808320887643167459284554946238308669157 rfl
  have hBridge42 : (q11EdgeS004G025082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (283244022332519366974986759661706256200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283244022332519366974986759661706256199999999 rfl
  have hInt45 : (2 : Int) * 283244022332519366974986759661706256200000000 ≤ (245866427003063274910829251363959595497110281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171111236344151090782514234768466274091330843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G025082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G025082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G025082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 245866427003063274910829251363959595497110281 : Int) - (Nat.log2 35405502791564920871873344957713282025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G025082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G025082F00LogDown_exact : rdn (q11EdgeS004G025082F00LogArgument / pow2z q11EdgeS004G025082F00LogK) = q11EdgeS004G025082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G025082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G025082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F00LogArgument = N3.frac (245866427003063274910829251363959595497110281) (35405502791564920871873344957713282025000000) := rfl
  have hInt10 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (283244022332519366974986759661706256200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (245866427003063274910829251363959595497110281 : Int) * 1 * (283244022332519366974986759661706256200000000 : Int) = (245866427003063274910829251363959595497110281 : Int) * 35405502791564920871873344957713282025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F00LogArgument / pow2z q11EdgeS004G025082F00LogK) = N3.frac (245866427003063274910829251363959595497110281) (283244022332519366974986759661706256200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (283244022332519366974986759661706256200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (954417301178 : Int) * 283244022332519366974986759661706256200000000 ≤ (245866427003063274910829251363959595497110281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202888001847406428573681748720015162894765056 rfl
  have hInt18 : (245866427003063274910829251363959595497110281 : Int) * 1099511627776 < ((954417301178 : Int)+1) * 283244022332519366974986759661706256200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80356020485112938401305010941691093305234943 rfl
  have hBridge19 : (rdn (q11EdgeS004G025082F00LogArgument / pow2z q11EdgeS004G025082F00LogK)) = N3.frac (954417301178) 1099511627776 := root129_rdn_cert (954417301178 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082F00LogDown = N3.frac (477208650589) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (954417301178 : Int) * 549755813888 = (477208650589 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G025082F00LogArgument / pow2z q11EdgeS004G025082F00LogK)) = q11EdgeS004G025082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082F00LogUp_exact : rup (q11EdgeS004G025082F00LogArgument / pow2z q11EdgeS004G025082F00LogK) = q11EdgeS004G025082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G025082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G025082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F00LogArgument = N3.frac (245866427003063274910829251363959595497110281) (35405502791564920871873344957713282025000000) := rfl
  have hInt10 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (283244022332519366974986759661706256200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (245866427003063274910829251363959595497110281 : Int) * 1 * (283244022332519366974986759661706256200000000 : Int) = (245866427003063274910829251363959595497110281 : Int) * 35405502791564920871873344957713282025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F00LogArgument / pow2z q11EdgeS004G025082F00LogK) = N3.frac (245866427003063274910829251363959595497110281) (283244022332519366974986759661706256200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (283244022332519366974986759661706256200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((954417301179 : Int)-1) * 283244022332519366974986759661706256200000000 < (245866427003063274910829251363959595497110281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202888001847406428573681748720015162894765055 rfl
  have hInt18 : (245866427003063274910829251363959595497110281 : Int) * 1099511627776 ≤ (954417301179 : Int) * 283244022332519366974986759661706256200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80356020485112938401305010941691093305234944 rfl
  have hBridge19 : (rup (q11EdgeS004G025082F00LogArgument / pow2z q11EdgeS004G025082F00LogK)) = N3.frac (954417301179) 1099511627776 := root129_rup_cert (954417301179 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082F00LogUp = N3.frac (954417301179) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (954417301179 : Int) * 1099511627776 = (954417301179 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G025082F00LogArgument / pow2z q11EdgeS004G025082F00LogK)) = q11EdgeS004G025082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082F00LogY_exact : logCoordinate q11EdgeS004G025082F00LogDown = q11EdgeS004G025082F00LogY := by
  have hBridge1 : q11EdgeS004G025082F00LogDown = N3.frac (477208650589) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((477208650589 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-72547163299 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G025082F00LogDown - (1 : Rat)) = N3.frac (-72547163299) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((477208650589 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1026964464477 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G025082F00LogDown + (1 : Rat)) = N3.frac (1026964464477) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-72547163299 : Int) * 549755813888 * (1026964464477 : Int) = (-72547163299 : Int) * 549755813888 * (1026964464477 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G025082F00LogDown - (1 : Rat)) / (q11EdgeS004G025082F00LogDown + (1 : Rat))) = N3.frac (-72547163299) (1026964464477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G025082F00LogDown = ((q11EdgeS004G025082F00LogDown - (1 : Rat)) / (q11EdgeS004G025082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G025082F00LogDown = N3.frac (-72547163299) (1026964464477) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G025082F00LogY = N3.frac (-72547163299) (1026964464477) := rfl
  have hInt23 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-72547163299 : Int) * 1026964464477 = (-72547163299 : Int) * 1026964464477 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G025082F00LogDown = q11EdgeS004G025082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G025082F00LogH0 : Rat := ((23961808291556439815036987618731244075321004382300529345809450611679970103021429891288972232723805109495141643817344500028 : Rat) / 23921895928348469528964712891449927656747978332798335286561314342895100636898807723038059072695562993198501132172291858565)
def q11EdgeS004G025082F00LogH1 : Rat := ((7583445535256485428175912667816226117793825086244772081264332305470726940216005834418017080667263 : Rat) / 22682178522734582067987222524513859507476863896478477386704807503394492803408369504705698530443485)
def q11EdgeS004G025082F00LogH2 : Rat := ((4316733537669357868229181456738831706334967615529309914742237768428441568 : Rat) / 21506707665570925788078638586618723076690505183208440639677045345783822965)
def q11EdgeS004G025082F00LogH3 : Rat := ((584903618031130426935876663655767539193598992395 : Rat) / 4078430774616469264625052678461392924264743477417)
def q11EdgeS004G025082F00LogH4 : Rat := ((431429034904015973955164 : Rat) / 3867072041427948447906273)
def q11EdgeS004G025082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082F00LogP1 : Rat := ((5263090902731772563401 : Rat) / 1054656011298531394883529)
def q11EdgeS004G025082F00LogP2 : Rat := ((27700125850417944646073533639950470564686801 : Rat) / 1112299302168127981261378003216743524799475493841)
def q11EdgeS004G025082F00LogP3 : Rat := ((145788280367859889464379869364281218760870666850381558356480370201 : Rat) / 1173093145394777770258834831997384895092209373629551307618747927951844889)
def q11EdgeS004G025082F00LogP4 : Rat := ((767296972128992461089315858088854776115331696019398955730305897039933724364123223613601 : Rat) / 1237209737603704476435666683155301427680556212535189675638444045639699607458638336620310828933281)
def q11EdgeS004G025082F00LogP5 : Rat := ((4038353713705734664570425767794507094058890352378266483425974214045892379682571752948738406619662338098417001 : Rat) / 1304830687000825610670802521351814235822616999970818288357889873248823671103571330347530494874303435992645516300306828649)
def q11EdgeS004G025082F00LogP6 : Rat := ((21254222692617721267325023119232280250908774112244382002264210917808843825216561967041584282597333810318877074964560654642008780401 : Rat) / 1376147527772213217333897522097255132333929897906628002096887192409291929662481228334696352358538865230556275689989758207141279694598898715422321)
theorem q11EdgeS004G025082F00LogH6_exact : hsum (q11EdgeS004G025082F00LogY ^ 2) 6 0 = q11EdgeS004G025082F00LogH6 := by
  have hBridge1 : q11EdgeS004G025082F00LogY = N3.frac (-72547163299) (1026964464477) := rfl
  have hInt2 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-72547163299 : Int) * (-72547163299 : Int) * (1054656011298531394883529 : Int) = (5263090902731772563401 : Int) * 1026964464477 * 1026964464477 := rfl
  have hBridge6 : (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) = N3.frac (5263090902731772563401) (1054656011298531394883529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F00LogY ^ 2) = (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) := pow_two q11EdgeS004G025082F00LogY
  have hBridge8 : (q11EdgeS004G025082F00LogY ^ 2) = N3.frac (5263090902731772563401) (1054656011298531394883529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G025082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G025082F00LogH5_exact : hsum (q11EdgeS004G025082F00LogY ^ 2) 5 1 = q11EdgeS004G025082F00LogH5 := by
  have hBridge1 : q11EdgeS004G025082F00LogY = N3.frac (-72547163299) (1026964464477) := rfl
  have hInt2 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-72547163299 : Int) * (-72547163299 : Int) * (1054656011298531394883529 : Int) = (5263090902731772563401 : Int) * 1026964464477 * 1026964464477 := rfl
  have hBridge6 : (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) = N3.frac (5263090902731772563401) (1054656011298531394883529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F00LogY ^ 2) = (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) := pow_two q11EdgeS004G025082F00LogY
  have hBridge8 : (q11EdgeS004G025082F00LogY ^ 2) = N3.frac (5263090902731772563401) (1054656011298531394883529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5263090902731772563401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1054656011298531394883529 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G025082F00LogY ^ 2) * q11EdgeS004G025082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082F00LogY ^ 2) * q11EdgeS004G025082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082F00LogY ^ 2) * q11EdgeS004G025082F00LogH6)) = q11EdgeS004G025082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F00LogY ^ 2) 5 0 q11EdgeS004G025082F00LogH6 q11EdgeS004G025082F00LogH5 q11EdgeS004G025082F00LogH6_exact hBridge32
theorem q11EdgeS004G025082F00LogH4_exact : hsum (q11EdgeS004G025082F00LogY ^ 2) 4 2 = q11EdgeS004G025082F00LogH4 := by
  have hBridge1 : q11EdgeS004G025082F00LogY = N3.frac (-72547163299) (1026964464477) := rfl
  have hInt2 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-72547163299 : Int) * (-72547163299 : Int) * (1054656011298531394883529 : Int) = (5263090902731772563401 : Int) * 1026964464477 * 1026964464477 := rfl
  have hBridge6 : (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) = N3.frac (5263090902731772563401) (1054656011298531394883529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F00LogY ^ 2) = (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) := pow_two q11EdgeS004G025082F00LogY
  have hBridge8 : (q11EdgeS004G025082F00LogY ^ 2) = N3.frac (5263090902731772563401) (1054656011298531394883529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F00LogH4 = N3.frac (431429034904015973955164) (3867072041427948447906273) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11601216124283845343718819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5263090902731772563401 : Int) * (1 : Int) * (11601216124283845343718819 : Int) = (5263090902731772563401 : Int) * 1054656011298531394883529 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G025082F00LogY ^ 2) * q11EdgeS004G025082F00LogH5) = N3.frac (5263090902731772563401) (11601216124283845343718819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11601216124283845343718819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3867072041427948447906273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11601216124283845343718819 + (5263090902731772563401 : Int) * 9) * (3867072041427948447906273 : Int) = (431429034904015973955164 : Int) * 9 * 11601216124283845343718819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082F00LogY ^ 2) * q11EdgeS004G025082F00LogH5)) = N3.frac (431429034904015973955164) (3867072041427948447906273) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3867072041427948447906273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3867072041427948447906273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (431429034904015973955164 : Int) * 3867072041427948447906273 = (431429034904015973955164 : Int) * 3867072041427948447906273 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082F00LogY ^ 2) * q11EdgeS004G025082F00LogH5)) = q11EdgeS004G025082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F00LogY ^ 2) 4 1 q11EdgeS004G025082F00LogH5 q11EdgeS004G025082F00LogH4 q11EdgeS004G025082F00LogH5_exact hBridge32
theorem q11EdgeS004G025082F00LogH3_exact : hsum (q11EdgeS004G025082F00LogY ^ 2) 3 3 = q11EdgeS004G025082F00LogH3 := by
  have hBridge1 : q11EdgeS004G025082F00LogY = N3.frac (-72547163299) (1026964464477) := rfl
  have hInt2 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-72547163299 : Int) * (-72547163299 : Int) * (1054656011298531394883529 : Int) = (5263090902731772563401 : Int) * 1026964464477 * 1026964464477 := rfl
  have hBridge6 : (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) = N3.frac (5263090902731772563401) (1054656011298531394883529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F00LogY ^ 2) = (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) := pow_two q11EdgeS004G025082F00LogY
  have hBridge8 : (q11EdgeS004G025082F00LogY ^ 2) = N3.frac (5263090902731772563401) (1054656011298531394883529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F00LogH3 = N3.frac (584903618031130426935876663655767539193598992395) (4078430774616469264625052678461392924264743477417) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F00LogH4 = N3.frac (431429034904015973955164) (3867072041427948447906273) := rfl
  have hInt19 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3867072041427948447906273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4078430774616469264625052678461392924264743477417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5263090902731772563401 : Int) * (431429034904015973955164 : Int) * (4078430774616469264625052678461392924264743477417 : Int) = (2270650228777674846583423875568550012921352764 : Int) * 1054656011298531394883529 * 3867072041427948447906273 := rfl
  have hBridge23 : ((q11EdgeS004G025082F00LogY ^ 2) * q11EdgeS004G025082F00LogH4) = N3.frac (2270650228777674846583423875568550012921352764) (4078430774616469264625052678461392924264743477417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4078430774616469264625052678461392924264743477417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4078430774616469264625052678461392924264743477417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4078430774616469264625052678461392924264743477417 + (2270650228777674846583423875568550012921352764 : Int) * 7) * (4078430774616469264625052678461392924264743477417 : Int) = (584903618031130426935876663655767539193598992395 : Int) * 7 * 4078430774616469264625052678461392924264743477417 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082F00LogY ^ 2) * q11EdgeS004G025082F00LogH4)) = N3.frac (584903618031130426935876663655767539193598992395) (4078430774616469264625052678461392924264743477417) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4078430774616469264625052678461392924264743477417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4078430774616469264625052678461392924264743477417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (584903618031130426935876663655767539193598992395 : Int) * 4078430774616469264625052678461392924264743477417 = (584903618031130426935876663655767539193598992395 : Int) * 4078430774616469264625052678461392924264743477417 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082F00LogY ^ 2) * q11EdgeS004G025082F00LogH4)) = q11EdgeS004G025082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F00LogY ^ 2) 3 2 q11EdgeS004G025082F00LogH4 q11EdgeS004G025082F00LogH3 q11EdgeS004G025082F00LogH4_exact hBridge32
theorem q11EdgeS004G025082F00LogH2_exact : hsum (q11EdgeS004G025082F00LogY ^ 2) 2 4 = q11EdgeS004G025082F00LogH2 := by
  have hBridge1 : q11EdgeS004G025082F00LogY = N3.frac (-72547163299) (1026964464477) := rfl
  have hInt2 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-72547163299 : Int) * (-72547163299 : Int) * (1054656011298531394883529 : Int) = (5263090902731772563401 : Int) * 1026964464477 * 1026964464477 := rfl
  have hBridge6 : (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) = N3.frac (5263090902731772563401) (1054656011298531394883529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F00LogY ^ 2) = (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) := pow_two q11EdgeS004G025082F00LogY
  have hBridge8 : (q11EdgeS004G025082F00LogY ^ 2) = N3.frac (5263090902731772563401) (1054656011298531394883529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F00LogH2 = N3.frac (4316733537669357868229181456738831706334967615529309914742237768428441568) (21506707665570925788078638586618723076690505183208440639677045345783822965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F00LogH3 = N3.frac (584903618031130426935876663655767539193598992395) (4078430774616469264625052678461392924264743477417) := rfl
  have hInt19 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4078430774616469264625052678461392924264743477417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4301341533114185157615727717323744615338101036641688127935409069156764593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5263090902731772563401 : Int) * (584903618031130426935876663655767539193598992395 : Int) * (4301341533114185157615727717323744615338101036641688127935409069156764593 : Int) = (3078400911034542122690747883017418199373315777524357361365739854335395 : Int) * 1054656011298531394883529 * 4078430774616469264625052678461392924264743477417 := rfl
  have hBridge23 : ((q11EdgeS004G025082F00LogY ^ 2) * q11EdgeS004G025082F00LogH3) = N3.frac (3078400911034542122690747883017418199373315777524357361365739854335395) (4301341533114185157615727717323744615338101036641688127935409069156764593) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4301341533114185157615727717323744615338101036641688127935409069156764593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21506707665570925788078638586618723076690505183208440639677045345783822965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4301341533114185157615727717323744615338101036641688127935409069156764593 + (3078400911034542122690747883017418199373315777524357361365739854335395 : Int) * 5) * (21506707665570925788078638586618723076690505183208440639677045345783822965 : Int) = (4316733537669357868229181456738831706334967615529309914742237768428441568 : Int) * 5 * 4301341533114185157615727717323744615338101036641688127935409069156764593 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082F00LogY ^ 2) * q11EdgeS004G025082F00LogH3)) = N3.frac (4316733537669357868229181456738831706334967615529309914742237768428441568) (21506707665570925788078638586618723076690505183208440639677045345783822965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21506707665570925788078638586618723076690505183208440639677045345783822965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21506707665570925788078638586618723076690505183208440639677045345783822965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4316733537669357868229181456738831706334967615529309914742237768428441568 : Int) * 21506707665570925788078638586618723076690505183208440639677045345783822965 = (4316733537669357868229181456738831706334967615529309914742237768428441568 : Int) * 21506707665570925788078638586618723076690505183208440639677045345783822965 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082F00LogY ^ 2) * q11EdgeS004G025082F00LogH3)) = q11EdgeS004G025082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F00LogY ^ 2) 2 3 q11EdgeS004G025082F00LogH3 q11EdgeS004G025082F00LogH2 q11EdgeS004G025082F00LogH3_exact hBridge32
theorem q11EdgeS004G025082F00LogH1_exact : hsum (q11EdgeS004G025082F00LogY ^ 2) 1 5 = q11EdgeS004G025082F00LogH1 := by
  have hBridge1 : q11EdgeS004G025082F00LogY = N3.frac (-72547163299) (1026964464477) := rfl
  have hInt2 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-72547163299 : Int) * (-72547163299 : Int) * (1054656011298531394883529 : Int) = (5263090902731772563401 : Int) * 1026964464477 * 1026964464477 := rfl
  have hBridge6 : (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) = N3.frac (5263090902731772563401) (1054656011298531394883529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F00LogY ^ 2) = (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) := pow_two q11EdgeS004G025082F00LogY
  have hBridge8 : (q11EdgeS004G025082F00LogY ^ 2) = N3.frac (5263090902731772563401) (1054656011298531394883529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F00LogH1 = N3.frac (7583445535256485428175912667816226117793825086244772081264332305470726940216005834418017080667263) (22682178522734582067987222524513859507476863896478477386704807503394492803408369504705698530443485) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F00LogH2 = N3.frac (4316733537669357868229181456738831706334967615529309914742237768428441568) (21506707665570925788078638586618723076690505183208440639677045345783822965) := rfl
  have hInt19 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21506707665570925788078638586618723076690505183208440639677045345783822965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22682178522734582067987222524513859507476863896478477386704807503394492803408369504705698530443485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5263090902731772563401 : Int) * (4316733537669357868229181456738831706334967615529309914742237768428441568 : Int) * (22682178522734582067987222524513859507476863896478477386704807503394492803408369504705698530443485 : Int) = (22719361011624738846838492978272948634870454085279619029396471005896005746549332849450903852768 : Int) * 1054656011298531394883529 * 21506707665570925788078638586618723076690505183208440639677045345783822965 := rfl
  have hBridge23 : ((q11EdgeS004G025082F00LogY ^ 2) * q11EdgeS004G025082F00LogH2) = N3.frac (22719361011624738846838492978272948634870454085279619029396471005896005746549332849450903852768) (22682178522734582067987222524513859507476863896478477386704807503394492803408369504705698530443485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22682178522734582067987222524513859507476863896478477386704807503394492803408369504705698530443485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22682178522734582067987222524513859507476863896478477386704807503394492803408369504705698530443485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22682178522734582067987222524513859507476863896478477386704807503394492803408369504705698530443485 + (22719361011624738846838492978272948634870454085279619029396471005896005746549332849450903852768 : Int) * 3) * (22682178522734582067987222524513859507476863896478477386704807503394492803408369504705698530443485 : Int) = (7583445535256485428175912667816226117793825086244772081264332305470726940216005834418017080667263 : Int) * 3 * 22682178522734582067987222524513859507476863896478477386704807503394492803408369504705698530443485 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082F00LogY ^ 2) * q11EdgeS004G025082F00LogH2)) = N3.frac (7583445535256485428175912667816226117793825086244772081264332305470726940216005834418017080667263) (22682178522734582067987222524513859507476863896478477386704807503394492803408369504705698530443485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22682178522734582067987222524513859507476863896478477386704807503394492803408369504705698530443485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22682178522734582067987222524513859507476863896478477386704807503394492803408369504705698530443485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7583445535256485428175912667816226117793825086244772081264332305470726940216005834418017080667263 : Int) * 22682178522734582067987222524513859507476863896478477386704807503394492803408369504705698530443485 = (7583445535256485428175912667816226117793825086244772081264332305470726940216005834418017080667263 : Int) * 22682178522734582067987222524513859507476863896478477386704807503394492803408369504705698530443485 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082F00LogY ^ 2) * q11EdgeS004G025082F00LogH2)) = q11EdgeS004G025082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F00LogY ^ 2) 1 4 q11EdgeS004G025082F00LogH2 q11EdgeS004G025082F00LogH1 q11EdgeS004G025082F00LogH2_exact hBridge32
theorem q11EdgeS004G025082F00LogH0_exact : hsum (q11EdgeS004G025082F00LogY ^ 2) 0 6 = q11EdgeS004G025082F00LogH0 := by
  have hBridge1 : q11EdgeS004G025082F00LogY = N3.frac (-72547163299) (1026964464477) := rfl
  have hInt2 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-72547163299 : Int) * (-72547163299 : Int) * (1054656011298531394883529 : Int) = (5263090902731772563401 : Int) * 1026964464477 * 1026964464477 := rfl
  have hBridge6 : (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) = N3.frac (5263090902731772563401) (1054656011298531394883529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F00LogY ^ 2) = (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) := pow_two q11EdgeS004G025082F00LogY
  have hBridge8 : (q11EdgeS004G025082F00LogY ^ 2) = N3.frac (5263090902731772563401) (1054656011298531394883529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F00LogH0 = N3.frac (23961808291556439815036987618731244075321004382300529345809450611679970103021429891288972232723805109495141643817344500028) (23921895928348469528964712891449927656747978332798335286561314342895100636898807723038059072695562993198501132172291858565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F00LogH1 = N3.frac (7583445535256485428175912667816226117793825086244772081264332305470726940216005834418017080667263) (22682178522734582067987222524513859507476863896478477386704807503394492803408369504705698530443485) := rfl
  have hInt19 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22682178522734582067987222524513859507476863896478477386704807503394492803408369504705698530443485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23921895928348469528964712891449927656747978332798335286561314342895100636898807723038059072695562993198501132172291858565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5263090902731772563401 : Int) * (7583445535256485428175912667816226117793825086244772081264332305470726940216005834418017080667263 : Int) * (23921895928348469528964712891449927656747978332798335286561314342895100636898807723038059072695562993198501132172291858565 : Int) = (39912363207970286072274727281316418573026049502194059248136268784869466122622168250913160028242116296640511645052641463 : Int) * 1054656011298531394883529 * 22682178522734582067987222524513859507476863896478477386704807503394492803408369504705698530443485 := rfl
  have hBridge23 : ((q11EdgeS004G025082F00LogY ^ 2) * q11EdgeS004G025082F00LogH1) = N3.frac (39912363207970286072274727281316418573026049502194059248136268784869466122622168250913160028242116296640511645052641463) (23921895928348469528964712891449927656747978332798335286561314342895100636898807723038059072695562993198501132172291858565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23921895928348469528964712891449927656747978332798335286561314342895100636898807723038059072695562993198501132172291858565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23921895928348469528964712891449927656747978332798335286561314342895100636898807723038059072695562993198501132172291858565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23921895928348469528964712891449927656747978332798335286561314342895100636898807723038059072695562993198501132172291858565 + (39912363207970286072274727281316418573026049502194059248136268784869466122622168250913160028242116296640511645052641463 : Int) * 1) * (23921895928348469528964712891449927656747978332798335286561314342895100636898807723038059072695562993198501132172291858565 : Int) = (23961808291556439815036987618731244075321004382300529345809450611679970103021429891288972232723805109495141643817344500028 : Int) * 1 * 23921895928348469528964712891449927656747978332798335286561314342895100636898807723038059072695562993198501132172291858565 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082F00LogY ^ 2) * q11EdgeS004G025082F00LogH1)) = N3.frac (23961808291556439815036987618731244075321004382300529345809450611679970103021429891288972232723805109495141643817344500028) (23921895928348469528964712891449927656747978332798335286561314342895100636898807723038059072695562993198501132172291858565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23921895928348469528964712891449927656747978332798335286561314342895100636898807723038059072695562993198501132172291858565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23921895928348469528964712891449927656747978332798335286561314342895100636898807723038059072695562993198501132172291858565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23961808291556439815036987618731244075321004382300529345809450611679970103021429891288972232723805109495141643817344500028 : Int) * 23921895928348469528964712891449927656747978332798335286561314342895100636898807723038059072695562993198501132172291858565 = (23961808291556439815036987618731244075321004382300529345809450611679970103021429891288972232723805109495141643817344500028 : Int) * 23921895928348469528964712891449927656747978332798335286561314342895100636898807723038059072695562993198501132172291858565 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082F00LogY ^ 2) * q11EdgeS004G025082F00LogH1)) = q11EdgeS004G025082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F00LogY ^ 2) 0 5 q11EdgeS004G025082F00LogH1 q11EdgeS004G025082F00LogH0 q11EdgeS004G025082F00LogH1_exact hBridge32
theorem q11EdgeS004G025082F00LogP0_exact : (q11EdgeS004G025082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G025082F00LogP0 := by
  have hBridge1 : q11EdgeS004G025082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G025082F00LogP1_exact : (q11EdgeS004G025082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G025082F00LogP1 := by
  have hBridge1 : q11EdgeS004G025082F00LogP1 = N3.frac (5263090902731772563401) (1054656011298531394883529) := rfl
  have hBridge2 : q11EdgeS004G025082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082F00LogY = N3.frac (-72547163299) (1026964464477) := rfl
  have hInt4 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-72547163299 : Int) * (-72547163299 : Int) * (1054656011298531394883529 : Int) = (5263090902731772563401 : Int) * 1026964464477 * 1026964464477 := rfl
  have hBridge8 : (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) = N3.frac (5263090902731772563401) (1054656011298531394883529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F00LogY ^ 2) = (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) := pow_two q11EdgeS004G025082F00LogY
  have hBridge10 : (q11EdgeS004G025082F00LogY ^ 2) = N3.frac (5263090902731772563401) (1054656011298531394883529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5263090902731772563401 : Int) * (1054656011298531394883529 : Int) = (5263090902731772563401 : Int) * 1 * 1054656011298531394883529 := rfl
  have hBridge15 : (q11EdgeS004G025082F00LogP0 * (q11EdgeS004G025082F00LogY ^ 2)) = N3.frac (5263090902731772563401) (1054656011298531394883529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5263090902731772563401 : Int) * 1054656011298531394883529 = (5263090902731772563401 : Int) * 1054656011298531394883529 := rfl
  have hBridge19 : (q11EdgeS004G025082F00LogP0 * (q11EdgeS004G025082F00LogY ^ 2)) = q11EdgeS004G025082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F00LogY ^ 2) 0 q11EdgeS004G025082F00LogP0 q11EdgeS004G025082F00LogP1 q11EdgeS004G025082F00LogP0_exact hBridge19
theorem q11EdgeS004G025082F00LogP2_exact : (q11EdgeS004G025082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G025082F00LogP2 := by
  have hBridge1 : q11EdgeS004G025082F00LogP2 = N3.frac (27700125850417944646073533639950470564686801) (1112299302168127981261378003216743524799475493841) := rfl
  have hBridge2 : q11EdgeS004G025082F00LogP1 = N3.frac (5263090902731772563401) (1054656011298531394883529) := rfl
  have hBridge3 : q11EdgeS004G025082F00LogY = N3.frac (-72547163299) (1026964464477) := rfl
  have hInt4 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-72547163299 : Int) * (-72547163299 : Int) * (1054656011298531394883529 : Int) = (5263090902731772563401 : Int) * 1026964464477 * 1026964464477 := rfl
  have hBridge8 : (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) = N3.frac (5263090902731772563401) (1054656011298531394883529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F00LogY ^ 2) = (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) := pow_two q11EdgeS004G025082F00LogY
  have hBridge10 : (q11EdgeS004G025082F00LogY ^ 2) = N3.frac (5263090902731772563401) (1054656011298531394883529) := hBridge9.trans hBridge8
  have hInt11 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1112299302168127981261378003216743524799475493841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5263090902731772563401 : Int) * (5263090902731772563401 : Int) * (1112299302168127981261378003216743524799475493841 : Int) = (27700125850417944646073533639950470564686801 : Int) * 1054656011298531394883529 * 1054656011298531394883529 := rfl
  have hBridge15 : (q11EdgeS004G025082F00LogP1 * (q11EdgeS004G025082F00LogY ^ 2)) = N3.frac (27700125850417944646073533639950470564686801) (1112299302168127981261378003216743524799475493841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1112299302168127981261378003216743524799475493841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1112299302168127981261378003216743524799475493841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27700125850417944646073533639950470564686801 : Int) * 1112299302168127981261378003216743524799475493841 = (27700125850417944646073533639950470564686801 : Int) * 1112299302168127981261378003216743524799475493841 := rfl
  have hBridge19 : (q11EdgeS004G025082F00LogP1 * (q11EdgeS004G025082F00LogY ^ 2)) = q11EdgeS004G025082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F00LogY ^ 2) 1 q11EdgeS004G025082F00LogP1 q11EdgeS004G025082F00LogP2 q11EdgeS004G025082F00LogP1_exact hBridge19
theorem q11EdgeS004G025082F00LogP3_exact : (q11EdgeS004G025082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G025082F00LogP3 := by
  have hBridge1 : q11EdgeS004G025082F00LogP3 = N3.frac (145788280367859889464379869364281218760870666850381558356480370201) (1173093145394777770258834831997384895092209373629551307618747927951844889) := rfl
  have hBridge2 : q11EdgeS004G025082F00LogP2 = N3.frac (27700125850417944646073533639950470564686801) (1112299302168127981261378003216743524799475493841) := rfl
  have hBridge3 : q11EdgeS004G025082F00LogY = N3.frac (-72547163299) (1026964464477) := rfl
  have hInt4 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-72547163299 : Int) * (-72547163299 : Int) * (1054656011298531394883529 : Int) = (5263090902731772563401 : Int) * 1026964464477 * 1026964464477 := rfl
  have hBridge8 : (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) = N3.frac (5263090902731772563401) (1054656011298531394883529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F00LogY ^ 2) = (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) := pow_two q11EdgeS004G025082F00LogY
  have hBridge10 : (q11EdgeS004G025082F00LogY ^ 2) = N3.frac (5263090902731772563401) (1054656011298531394883529) := hBridge9.trans hBridge8
  have hInt11 : (1112299302168127981261378003216743524799475493841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1173093145394777770258834831997384895092209373629551307618747927951844889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27700125850417944646073533639950470564686801 : Int) * (5263090902731772563401 : Int) * (1173093145394777770258834831997384895092209373629551307618747927951844889 : Int) = (145788280367859889464379869364281218760870666850381558356480370201 : Int) * 1112299302168127981261378003216743524799475493841 * 1054656011298531394883529 := rfl
  have hBridge15 : (q11EdgeS004G025082F00LogP2 * (q11EdgeS004G025082F00LogY ^ 2)) = N3.frac (145788280367859889464379869364281218760870666850381558356480370201) (1173093145394777770258834831997384895092209373629551307618747927951844889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1173093145394777770258834831997384895092209373629551307618747927951844889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1173093145394777770258834831997384895092209373629551307618747927951844889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (145788280367859889464379869364281218760870666850381558356480370201 : Int) * 1173093145394777770258834831997384895092209373629551307618747927951844889 = (145788280367859889464379869364281218760870666850381558356480370201 : Int) * 1173093145394777770258834831997384895092209373629551307618747927951844889 := rfl
  have hBridge19 : (q11EdgeS004G025082F00LogP2 * (q11EdgeS004G025082F00LogY ^ 2)) = q11EdgeS004G025082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F00LogY ^ 2) 2 q11EdgeS004G025082F00LogP2 q11EdgeS004G025082F00LogP3 q11EdgeS004G025082F00LogP2_exact hBridge19
theorem q11EdgeS004G025082F00LogP4_exact : (q11EdgeS004G025082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G025082F00LogP4 := by
  have hBridge1 : q11EdgeS004G025082F00LogP4 = N3.frac (767296972128992461089315858088854776115331696019398955730305897039933724364123223613601) (1237209737603704476435666683155301427680556212535189675638444045639699607458638336620310828933281) := rfl
  have hBridge2 : q11EdgeS004G025082F00LogP3 = N3.frac (145788280367859889464379869364281218760870666850381558356480370201) (1173093145394777770258834831997384895092209373629551307618747927951844889) := rfl
  have hBridge3 : q11EdgeS004G025082F00LogY = N3.frac (-72547163299) (1026964464477) := rfl
  have hInt4 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-72547163299 : Int) * (-72547163299 : Int) * (1054656011298531394883529 : Int) = (5263090902731772563401 : Int) * 1026964464477 * 1026964464477 := rfl
  have hBridge8 : (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) = N3.frac (5263090902731772563401) (1054656011298531394883529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F00LogY ^ 2) = (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) := pow_two q11EdgeS004G025082F00LogY
  have hBridge10 : (q11EdgeS004G025082F00LogY ^ 2) = N3.frac (5263090902731772563401) (1054656011298531394883529) := hBridge9.trans hBridge8
  have hInt11 : (1173093145394777770258834831997384895092209373629551307618747927951844889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1237209737603704476435666683155301427680556212535189675638444045639699607458638336620310828933281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145788280367859889464379869364281218760870666850381558356480370201 : Int) * (5263090902731772563401 : Int) * (1237209737603704476435666683155301427680556212535189675638444045639699607458638336620310828933281 : Int) = (767296972128992461089315858088854776115331696019398955730305897039933724364123223613601 : Int) * 1173093145394777770258834831997384895092209373629551307618747927951844889 * 1054656011298531394883529 := rfl
  have hBridge15 : (q11EdgeS004G025082F00LogP3 * (q11EdgeS004G025082F00LogY ^ 2)) = N3.frac (767296972128992461089315858088854776115331696019398955730305897039933724364123223613601) (1237209737603704476435666683155301427680556212535189675638444045639699607458638336620310828933281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1237209737603704476435666683155301427680556212535189675638444045639699607458638336620310828933281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1237209737603704476435666683155301427680556212535189675638444045639699607458638336620310828933281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (767296972128992461089315858088854776115331696019398955730305897039933724364123223613601 : Int) * 1237209737603704476435666683155301427680556212535189675638444045639699607458638336620310828933281 = (767296972128992461089315858088854776115331696019398955730305897039933724364123223613601 : Int) * 1237209737603704476435666683155301427680556212535189675638444045639699607458638336620310828933281 := rfl
  have hBridge19 : (q11EdgeS004G025082F00LogP3 * (q11EdgeS004G025082F00LogY ^ 2)) = q11EdgeS004G025082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F00LogY ^ 2) 3 q11EdgeS004G025082F00LogP3 q11EdgeS004G025082F00LogP4 q11EdgeS004G025082F00LogP3_exact hBridge19
theorem q11EdgeS004G025082F00LogP5_exact : (q11EdgeS004G025082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G025082F00LogP5 := by
  have hBridge1 : q11EdgeS004G025082F00LogP5 = N3.frac (4038353713705734664570425767794507094058890352378266483425974214045892379682571752948738406619662338098417001) (1304830687000825610670802521351814235822616999970818288357889873248823671103571330347530494874303435992645516300306828649) := rfl
  have hBridge2 : q11EdgeS004G025082F00LogP4 = N3.frac (767296972128992461089315858088854776115331696019398955730305897039933724364123223613601) (1237209737603704476435666683155301427680556212535189675638444045639699607458638336620310828933281) := rfl
  have hBridge3 : q11EdgeS004G025082F00LogY = N3.frac (-72547163299) (1026964464477) := rfl
  have hInt4 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-72547163299 : Int) * (-72547163299 : Int) * (1054656011298531394883529 : Int) = (5263090902731772563401 : Int) * 1026964464477 * 1026964464477 := rfl
  have hBridge8 : (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) = N3.frac (5263090902731772563401) (1054656011298531394883529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F00LogY ^ 2) = (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) := pow_two q11EdgeS004G025082F00LogY
  have hBridge10 : (q11EdgeS004G025082F00LogY ^ 2) = N3.frac (5263090902731772563401) (1054656011298531394883529) := hBridge9.trans hBridge8
  have hInt11 : (1237209737603704476435666683155301427680556212535189675638444045639699607458638336620310828933281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1304830687000825610670802521351814235822616999970818288357889873248823671103571330347530494874303435992645516300306828649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (767296972128992461089315858088854776115331696019398955730305897039933724364123223613601 : Int) * (5263090902731772563401 : Int) * (1304830687000825610670802521351814235822616999970818288357889873248823671103571330347530494874303435992645516300306828649 : Int) = (4038353713705734664570425767794507094058890352378266483425974214045892379682571752948738406619662338098417001 : Int) * 1237209737603704476435666683155301427680556212535189675638444045639699607458638336620310828933281 * 1054656011298531394883529 := rfl
  have hBridge15 : (q11EdgeS004G025082F00LogP4 * (q11EdgeS004G025082F00LogY ^ 2)) = N3.frac (4038353713705734664570425767794507094058890352378266483425974214045892379682571752948738406619662338098417001) (1304830687000825610670802521351814235822616999970818288357889873248823671103571330347530494874303435992645516300306828649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1304830687000825610670802521351814235822616999970818288357889873248823671103571330347530494874303435992645516300306828649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1304830687000825610670802521351814235822616999970818288357889873248823671103571330347530494874303435992645516300306828649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4038353713705734664570425767794507094058890352378266483425974214045892379682571752948738406619662338098417001 : Int) * 1304830687000825610670802521351814235822616999970818288357889873248823671103571330347530494874303435992645516300306828649 = (4038353713705734664570425767794507094058890352378266483425974214045892379682571752948738406619662338098417001 : Int) * 1304830687000825610670802521351814235822616999970818288357889873248823671103571330347530494874303435992645516300306828649 := rfl
  have hBridge19 : (q11EdgeS004G025082F00LogP4 * (q11EdgeS004G025082F00LogY ^ 2)) = q11EdgeS004G025082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F00LogY ^ 2) 4 q11EdgeS004G025082F00LogP4 q11EdgeS004G025082F00LogP5 q11EdgeS004G025082F00LogP4_exact hBridge19
theorem q11EdgeS004G025082F00LogP6_exact : (q11EdgeS004G025082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G025082F00LogP6 := by
  have hBridge1 : q11EdgeS004G025082F00LogP6 = N3.frac (21254222692617721267325023119232280250908774112244382002264210917808843825216561967041584282597333810318877074964560654642008780401) (1376147527772213217333897522097255132333929897906628002096887192409291929662481228334696352358538865230556275689989758207141279694598898715422321) := rfl
  have hBridge2 : q11EdgeS004G025082F00LogP5 = N3.frac (4038353713705734664570425767794507094058890352378266483425974214045892379682571752948738406619662338098417001) (1304830687000825610670802521351814235822616999970818288357889873248823671103571330347530494874303435992645516300306828649) := rfl
  have hBridge3 : q11EdgeS004G025082F00LogY = N3.frac (-72547163299) (1026964464477) := rfl
  have hInt4 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-72547163299 : Int) * (-72547163299 : Int) * (1054656011298531394883529 : Int) = (5263090902731772563401 : Int) * 1026964464477 * 1026964464477 := rfl
  have hBridge8 : (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) = N3.frac (5263090902731772563401) (1054656011298531394883529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F00LogY ^ 2) = (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) := pow_two q11EdgeS004G025082F00LogY
  have hBridge10 : (q11EdgeS004G025082F00LogY ^ 2) = N3.frac (5263090902731772563401) (1054656011298531394883529) := hBridge9.trans hBridge8
  have hInt11 : (1304830687000825610670802521351814235822616999970818288357889873248823671103571330347530494874303435992645516300306828649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1376147527772213217333897522097255132333929897906628002096887192409291929662481228334696352358538865230556275689989758207141279694598898715422321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4038353713705734664570425767794507094058890352378266483425974214045892379682571752948738406619662338098417001 : Int) * (5263090902731772563401 : Int) * (1376147527772213217333897522097255132333929897906628002096887192409291929662481228334696352358538865230556275689989758207141279694598898715422321 : Int) = (21254222692617721267325023119232280250908774112244382002264210917808843825216561967041584282597333810318877074964560654642008780401 : Int) * 1304830687000825610670802521351814235822616999970818288357889873248823671103571330347530494874303435992645516300306828649 * 1054656011298531394883529 := rfl
  have hBridge15 : (q11EdgeS004G025082F00LogP5 * (q11EdgeS004G025082F00LogY ^ 2)) = N3.frac (21254222692617721267325023119232280250908774112244382002264210917808843825216561967041584282597333810318877074964560654642008780401) (1376147527772213217333897522097255132333929897906628002096887192409291929662481228334696352358538865230556275689989758207141279694598898715422321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1376147527772213217333897522097255132333929897906628002096887192409291929662481228334696352358538865230556275689989758207141279694598898715422321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1376147527772213217333897522097255132333929897906628002096887192409291929662481228334696352358538865230556275689989758207141279694598898715422321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21254222692617721267325023119232280250908774112244382002264210917808843825216561967041584282597333810318877074964560654642008780401 : Int) * 1376147527772213217333897522097255132333929897906628002096887192409291929662481228334696352358538865230556275689989758207141279694598898715422321 = (21254222692617721267325023119232280250908774112244382002264210917808843825216561967041584282597333810318877074964560654642008780401 : Int) * 1376147527772213217333897522097255132333929897906628002096887192409291929662481228334696352358538865230556275689989758207141279694598898715422321 := rfl
  have hBridge19 : (q11EdgeS004G025082F00LogP5 * (q11EdgeS004G025082F00LogY ^ 2)) = q11EdgeS004G025082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F00LogY ^ 2) 5 q11EdgeS004G025082F00LogP5 q11EdgeS004G025082F00LogP6 q11EdgeS004G025082F00LogP5_exact hBridge19
def q11EdgeS004G025082F00LogPositive : QI := ⟨((1065383421627 : Rat) / 549755813888), ((2130766843257 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G025082F00LogPositive_exact : logPos q11EdgeS004G025082F00LogArgument q11EdgeS004G025082F00LogK = q11EdgeS004G025082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G025082F00LogArgument q11EdgeS004G025082F00LogK q11EdgeS004G025082F00LogDown q11EdgeS004G025082F00LogUp q11EdgeS004G025082F00LogY q11EdgeS004G025082F00LogH0 q11EdgeS004G025082F00LogP6 q11EdgeS004G025082F00LogPositive
    q11EdgeS004G025082F00LogDown_exact q11EdgeS004G025082F00LogUp_exact q11EdgeS004G025082F00LogY_exact q11EdgeS004G025082F00LogH0_exact q11EdgeS004G025082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F00LogDown = N3.frac (477208650589) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G025082F00LogUp = N3.frac (954417301179) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G025082F00LogY = N3.frac (-72547163299) (1026964464477) := rfl
  have hBridge7 : q11EdgeS004G025082F00LogH0 = N3.frac (23961808291556439815036987618731244075321004382300529345809450611679970103021429891288972232723805109495141643817344500028) (23921895928348469528964712891449927656747978332798335286561314342895100636898807723038059072695562993198501132172291858565) := rfl
  have hBridge8 : q11EdgeS004G025082F00LogP6 = N3.frac (21254222692617721267325023119232280250908774112244382002264210917808843825216561967041584282597333810318877074964560654642008780401) (1376147527772213217333897522097255132333929897906628002096887192409291929662481228334696352358538865230556275689989758207141279694598898715422321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (477208650589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 477208650588 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G025082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1026964464477 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1026964464476 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-72547163299 : Int) * 1 < (0 : Int) * 1026964464477 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72547163298 rfl
  have hBridge16 : q11EdgeS004G025082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G025082F00LogY) = N3.frac (72547163299) (1026964464477) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-72547163299) (1026964464477))
  have hInt18 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23921895928348469528964712891449927656747978332798335286561314342895100636898807723038059072695562993198501132172291858565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24566937041330912772855798814797933188072579043894641682400532518976526175359805699329572071080290062164117908560395904228952250695505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-72547163299 : Int) * (23961808291556439815036987618731244075321004382300529345809450611679970103021429891288972232723805109495141643817344500028 : Int) * (24566937041330912772855798814797933188072579043894641682400532518976526175359805699329572071080290062164117908560395904228952250695505 : Int) = (-1738361219066877242136553696501136715125739160767451127744579854863022227791333527619820886165290520843194616281152185172070826072372 : Int) * 1026964464477 * 23921895928348469528964712891449927656747978332798335286561314342895100636898807723038059072695562993198501132172291858565 := rfl
  have hBridge22 : (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogH0) = N3.frac (-1738361219066877242136553696501136715125739160767451127744579854863022227791333527619820886165290520843194616281152185172070826072372) (24566937041330912772855798814797933188072579043894641682400532518976526175359805699329572071080290062164117908560395904228952250695505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24566937041330912772855798814797933188072579043894641682400532518976526175359805699329572071080290062164117908560395904228952250695505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24566937041330912772855798814797933188072579043894641682400532518976526175359805699329572071080290062164117908560395904228952250695505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1738361219066877242136553696501136715125739160767451127744579854863022227791333527619820886165290520843194616281152185172070826072372 : Int) * (24566937041330912772855798814797933188072579043894641682400532518976526175359805699329572071080290062164117908560395904228952250695505 : Int) = (-3476722438133754484273107393002273430251478321534902255489159709726044455582667055239641772330581041686389232562304370344141652144744 : Int) * 1 * 24566937041330912772855798814797933188072579043894641682400532518976526175359805699329572071080290062164117908560395904228952250695505 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogH0)) = N3.frac (-3476722438133754484273107393002273430251478321534902255489159709726044455582667055239641772330581041686389232562304370344141652144744) (24566937041330912772855798814797933188072579043894641682400532518976526175359805699329572071080290062164117908560395904228952250695505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1376147527772213217333897522097255132333929897906628002096887192409291929662481228334696352358538865230556275689989758207141279694598898715422321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1413254608899938431580367282479804890888954084740539509522282188621288545944587986015806598018292161629689500800781905706811559938644232128597647106657391117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72547163299 : Int) * (21254222692617721267325023119232280250908774112244382002264210917808843825216561967041584282597333810318877074964560654642008780401 : Int) * (1413254608899938431580367282479804890888954084740539509522282188621288545944587986015806598018292161629689500800781905706811559938644232128597647106657391117 : Int) = (1541933564474649306561893685139894582874811528672896936513598297197656860254373735062318470873260539799217466419761446450104153377143177702899 : Int) * 1026964464477 * 1376147527772213217333897522097255132333929897906628002096887192409291929662481228334696352358538865230556275689989758207141279694598898715422321 := rfl
  have hBridge32 : ((-q11EdgeS004G025082F00LogY) * q11EdgeS004G025082F00LogP6) = N3.frac (1541933564474649306561893685139894582874811528672896936513598297197656860254373735062318470873260539799217466419761446450104153377143177702899) (1413254608899938431580367282479804890888954084740539509522282188621288545944587986015806598018292161629689500800781905706811559938644232128597647106657391117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1026964464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-72547163299 : Int) * (-72547163299 : Int) * (1054656011298531394883529 : Int) = (5263090902731772563401 : Int) * 1026964464477 * 1026964464477 := rfl
  have hBridge37 : (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) = N3.frac (5263090902731772563401) (1054656011298531394883529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G025082F00LogY ^ 2) = (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogY) := pow_two q11EdgeS004G025082F00LogY
  have hBridge39 : (q11EdgeS004G025082F00LogY ^ 2) = N3.frac (5263090902731772563401) (1054656011298531394883529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1054656011298531394883529 - (5263090902731772563401 : Int) * 1) * (1054656011298531394883529 : Int) = (1049392920395799622320128 : Int) * 1 * 1054656011298531394883529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G025082F00LogY ^ 2)) = N3.frac (1049392920395799622320128) (1054656011298531394883529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1413254608899938431580367282479804890888954084740539509522282188621288545944587986015806598018292161629689500800781905706811559938644232128597647106657391117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1054656011298531394883529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1406201989471744998736013538042099370568195128364041126757341450883302412221657806260047410505912761864638094409865035717471121006930069734632880484168761344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1049392920395799622320128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1541933564474649306561893685139894582874811528672896936513598297197656860254373735062318470873260539799217466419761446450104153377143177702899 : Int) * 1054656011298531394883529 * (1406201989471744998736013538042099370568195128364041126757341450883302412221657806260047410505912761864638094409865035717471121006930069734632880484168761344 : Int) = (1541933564474649306561893685139894582874811528672896936513598297197656860254373735062318470873260539799217466419761446450104153377143177702899 : Int) * 1413254608899938431580367282479804890888954084740539509522282188621288545944587986015806598018292161629689500800781905706811559938644232128597647106657391117 * (1049392920395799622320128 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G025082F00LogY) * q11EdgeS004G025082F00LogP6) / ((1 : Rat) - (q11EdgeS004G025082F00LogY ^ 2))) = N3.frac (1541933564474649306561893685139894582874811528672896936513598297197656860254373735062318470873260539799217466419761446450104153377143177702899) (1406201989471744998736013538042099370568195128364041126757341450883302412221657806260047410505912761864638094409865035717471121006930069734632880484168761344) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1406201989471744998736013538042099370568195128364041126757341450883302412221657806260047410505912761864638094409865035717471121006930069734632880484168761344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (703100994735872499368006769021049685284097564182020563378670725441651206110828903130023705252956380932319047204932517858735560503465034867316440242084380672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1541933564474649306561893685139894582874811528672896936513598297197656860254373735062318470873260539799217466419761446450104153377143177702899 : Int) * (703100994735872499368006769021049685284097564182020563378670725441651206110828903130023705252956380932319047204932517858735560503465034867316440242084380672 : Int) = (1541933564474649306561893685139894582874811528672896936513598297197656860254373735062318470873260539799217466419761446450104153377143177702899 : Int) * 1 * 1406201989471744998736013538042099370568195128364041126757341450883302412221657806260047410505912761864638094409865035717471121006930069734632880484168761344 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G025082F00LogY) * q11EdgeS004G025082F00LogP6) / ((1 : Rat) - (q11EdgeS004G025082F00LogY ^ 2)))) = N3.frac (1541933564474649306561893685139894582874811528672896936513598297197656860254373735062318470873260539799217466419761446450104153377143177702899) (703100994735872499368006769021049685284097564182020563378670725441651206110828903130023705252956380932319047204932517858735560503465034867316440242084380672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G025082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G025082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G025082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G025082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((954417301179 : Int) * 549755813888 - (477208650589 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G025082F00LogUp - q11EdgeS004G025082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (954417301178 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (477208650589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (954417301178 : Int) = (1 : Int) * 1099511627776 * (477208650589 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G025082F00LogUp - q11EdgeS004G025082F00LogDown) / q11EdgeS004G025082F00LogDown) = N3.frac (1) (954417301178) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (24566937041330912772855798814797933188072579043894641682400532518976526175359805699329572071080290062164117908560395904228952250695505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (703100994735872499368006769021049685284097564182020563378670725441651206110828903130023705252956380932319047204932517858735560503465034867316440242084380672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (319591361243578408803639440464113493310953438264554801535759420655296002777649501422738047842252900423781385093151144481243436592484106757871109200947445760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3476722438133754484273107393002273430251478321534902255489159709726044455582667055239641772330581041686389232562304370344141652144744 : Int) * 703100994735872499368006769021049685284097564182020563378670725441651206110828903130023705252956380932319047204932517858735560503465034867316440242084380672 - (1541933564474649306561893685139894582874811528672896936513598297197656860254373735062318470873260539799217466419761446450104153377143177702899 : Int) * 24566937041330912772855798814797933188072579043894641682400532518976526175359805699329572071080290062164117908560395904228952250695505) * (319591361243578408803639440464113493310953438264554801535759420655296002777649501422738047842252900423781385093151144481243436592484106757871109200947445760 : Int) = (-45228693133374073565748788339857032531019300313571805489785050004165128727483897130585944743174222747183435750422210557074126173103698205797252544062930333 : Int) * 24566937041330912772855798814797933188072579043894641682400532518976526175359805699329572071080290062164117908560395904228952250695505 * 703100994735872499368006769021049685284097564182020563378670725441651206110828903130023705252956380932319047204932517858735560503465034867316440242084380672 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082F00LogY) * q11EdgeS004G025082F00LogP6) / ((1 : Rat) - (q11EdgeS004G025082F00LogY ^ 2))))) = N3.frac (-45228693133374073565748788339857032531019300313571805489785050004165128727483897130585944743174222747183435750422210557074126173103698205797252544062930333) (319591361243578408803639440464113493310953438264554801535759420655296002777649501422738047842252900423781385093151144481243436592484106757871109200947445760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G025082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (319591361243578408803639440464113493310953438264554801535759420655296002777649501422738047842252900423781385093151144481243436592484106757871109200947445760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (30478607296331253891338295027171468096824020220237236169410650315789795186772298948549084457612314264658106335940470169185966166733179736888037605376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-45228693133374073565748788339857032531019300313571805489785050004165128727483897130585944743174222747183435750422210557074126173103698205797252544062930333 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 319591361243578408803639440464113493310953438264554801535759420655296002777649501422738047842252900423781385093151144481243436592484106757871109200947445760) * (30478607296331253891338295027171468096824020220237236169410650315789795186772298948549084457612314264658106335940470169185966166733179736888037605376000000000000000000000 : Int) = (59065137843945501224827572766222062548965240145624991110144359808146753998853969880419480996790536817037365807866375263139083254047049459777017000182761436694088920299251 : Int) * 319591361243578408803639440464113493310953438264554801535759420655296002777649501422738047842252900423781385093151144481243436592484106757871109200947445760 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082F00LogY) * q11EdgeS004G025082F00LogP6) / ((1 : Rat) - (q11EdgeS004G025082F00LogY ^ 2))))) + ((q11EdgeS004G025082F00LogK : Rat) * L2.lo)) = N3.frac (59065137843945501224827572766222062548965240145624991110144359808146753998853969880419480996790536817037365807866375263139083254047049459777017000182761436694088920299251) (30478607296331253891338295027171468096824020220237236169410650315789795186772298948549084457612314264658106335940470169185966166733179736888037605376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (24566937041330912772855798814797933188072579043894641682400532518976526175359805699329572071080290062164117908560395904228952250695505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (703100994735872499368006769021049685284097564182020563378670725441651206110828903130023705252956380932319047204932517858735560503465034867316440242084380672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3515504973679362496840033845105248426420487820910102816893353627208256030554144515650118526264781904661595236024662589293677802517325174336582201210421903360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3476722438133754484273107393002273430251478321534902255489159709726044455582667055239641772330581041686389232562304370344141652144744 : Int) * 703100994735872499368006769021049685284097564182020563378670725441651206110828903130023705252956380932319047204932517858735560503465034867316440242084380672 + (1541933564474649306561893685139894582874811528672896936513598297197656860254373735062318470873260539799217466419761446450104153377143177702899 : Int) * 24566937041330912772855798814797933188072579043894641682400532518976526175359805699329572071080290062164117908560395904228952250695505) * (3515504973679362496840033845105248426420487820910102816893353627208256030554144515650118526264781904661595236024662589293677802517325174336582201210421903360 : Int) = (-497515624467099389887591925245361738904360904503461112272348821076451280019350891867842848437565827034309060649246323953151190289676179222236006552915204673 : Int) * 24566937041330912772855798814797933188072579043894641682400532518976526175359805699329572071080290062164117908560395904228952250695505 * 703100994735872499368006769021049685284097564182020563378670725441651206110828903130023705252956380932319047204932517858735560503465034867316440242084380672 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082F00LogY) * q11EdgeS004G025082F00LogP6) / ((1 : Rat) - (q11EdgeS004G025082F00LogY ^ 2))))) = N3.frac (-497515624467099389887591925245361738904360904503461112272348821076451280019350891867842848437565827034309060649246323953151190289676179222236006552915204673) (3515504973679362496840033845105248426420487820910102816893353627208256030554144515650118526264781904661595236024662589293677802517325174336582201210421903360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3515504973679362496840033845105248426420487820910102816893353627208256030554144515650118526264781904661595236024662589293677802517325174336582201210421903360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (954417301178 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3515504973679362496840033845105248426420487820910102816893353627208256030554144515650118526264781904661595236024662589293677802517325174336582201210421903360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-497515624467099389887591925245361738904360904503461112272348821076451280019350891867842848437565827034309060649246323953151190289676179222236006552915204673 : Int) * 954417301178 + (1 : Int) * 3515504973679362496840033845105248426420487820910102816893353627208256030554144515650118526264781904661595236024662589293677802517325174336582201210421903360) * (3515504973679362496840033845105248426420487820910102816893353627208256030554144515650118526264781904661595236024662589293677802517325174336582201210421903360 : Int) = (-497515624463415985396348616887313936753954643538533179381542045181333943375557832517215066857526789786159015562740827747119312977112663946142934707822975553 : Int) * 3515504973679362496840033845105248426420487820910102816893353627208256030554144515650118526264781904661595236024662589293677802517325174336582201210421903360 * 954417301178 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082F00LogY) * q11EdgeS004G025082F00LogP6) / ((1 : Rat) - (q11EdgeS004G025082F00LogY ^ 2))))) + ((q11EdgeS004G025082F00LogUp - q11EdgeS004G025082F00LogDown) / q11EdgeS004G025082F00LogDown)) = N3.frac (-497515624463415985396348616887313936753954643538533179381542045181333943375557832517215066857526789786159015562740827747119312977112663946142934707822975553) (3515504973679362496840033845105248426420487820910102816893353627208256030554144515650118526264781904661595236024662589293677802517325174336582201210421903360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G025082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3515504973679362496840033845105248426420487820910102816893353627208256030554144515650118526264781904661595236024662589293677802517325174336582201210421903360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (335264680259643792804721245298886149065064222422609597863517153473687747054495288434039929033735456911239169695345171861045627834064977105768413659136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-497515624463415985396348616887313936753954643538533179381542045181333943375557832517215066857526789786159015562740827747119312977112663946142934707822975553 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 3515504973679362496840033845105248426420487820910102816893353627208256030554144515650118526264781904661595236024662589293677802517325174336582201210421903360) * (335264680259643792804721245298886149065064222422609597863517153473687747054495288434039929033735456911239169695345171861045627834064977105768413659136000000000000000000000 : Int) = (649716516283753260802570555999059554014739330582556552972749282231122470893735707487796424964430029550609984502708433910944640205061176954495798898946910078023267250987919 : Int) * 3515504973679362496840033845105248426420487820910102816893353627208256030554144515650118526264781904661595236024662589293677802517325174336582201210421903360 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082F00LogY) * q11EdgeS004G025082F00LogP6) / ((1 : Rat) - (q11EdgeS004G025082F00LogY ^ 2))))) + ((q11EdgeS004G025082F00LogUp - q11EdgeS004G025082F00LogDown) / q11EdgeS004G025082F00LogDown)) + ((q11EdgeS004G025082F00LogK : Rat) * L2.hi)) = N3.frac (649716516283753260802570555999059554014739330582556552972749282231122470893735707487796424964430029550609984502708433910944640205061176954495798898946910078023267250987919) (335264680259643792804721245298886149065064222422609597863517153473687747054495288434039929033735456911239169695345171861045627834064977105768413659136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (30478607296331253891338295027171468096824020220237236169410650315789795186772298948549084457612314264658106335940470169185966166733179736888037605376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2130766843254 : Int) * 30478607296331253891338295027171468096824020220237236169410650315789795186772298948549084457612314264658106335940470169185966166733179736888037605376000000000000000000000 ≤ (59065137843945501224827572766222062548965240145624991110144359808146753998853969880419480996790536817037365807866375263139083254047049459777017000182761436694088920299251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28259528395863848667231869850370109122515700699551828018188433224550893847383567263836531550664434208991463409977328173549873538687213822711617020694084915515796043595776 rfl
  have hInt115 : (59065137843945501224827572766222062548965240145624991110144359808146753998853969880419480996790536817037365807866375263139083254047049459777017000182761436694088920299251 : Int) * 1099511627776 < ((2130766843254 : Int)+1) * 30478607296331253891338295027171468096824020220237236169410650315789795186772298948549084457612314264658106335940470169185966166733179736888037605376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2219078900467405224106425176801358974308319520685408151222217091238901339388731684712552906947880055666642925963141995636092628045965914176420584681915084484203956404223 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082F00LogY) * q11EdgeS004G025082F00LogP6) / ((1 : Rat) - (q11EdgeS004G025082F00LogY ^ 2))))) + ((q11EdgeS004G025082F00LogK : Rat) * L2.lo))) = N3.frac (2130766843254) 1099511627776 := root129_rdn_cert (2130766843254 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (335264680259643792804721245298886149065064222422609597863517153473687747054495288434039929033735456911239169695345171861045627834064977105768413659136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2130766843257 : Int)-1) * 335264680259643792804721245298886149065064222422609597863517153473687747054495288434039929033735456911239169695345171861045627834064977105768413659136000000000000000000000 < (649716516283753260802570555999059554014739330582556552972749282231122470893735707487796424964430029550609984502708433910944640205061176954495798898946910078023267250987919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28175242251393893070462103601488300825228309309088039340585371628991320517571705683142838687072035321952966485468078318229256853980128062658907706045739535599563800838143 rfl
  have hInt119 : (649716516283753260802570555999059554014739330582556552972749282231122470893735707487796424964430029550609984502708433910944640205061176954495798898946910078023267250987919 : Int) * 1099511627776 ≤ (2130766843257 : Int) * 335264680259643792804721245298886149065064222422609597863517153473687747054495288434039929033735456911239169695345171861045627834064977105768413659136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 307089438008249899734259141697397848239835913113521558522931781844696426536923582750897090346663421589286203209877093542816370980084849043109505953090260464400436199161856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082F00LogY) * q11EdgeS004G025082F00LogP6) / ((1 : Rat) - (q11EdgeS004G025082F00LogY ^ 2))))) + ((q11EdgeS004G025082F00LogUp - q11EdgeS004G025082F00LogDown) / q11EdgeS004G025082F00LogDown)) + ((q11EdgeS004G025082F00LogK : Rat) * L2.hi))) = N3.frac (2130766843257) 1099511627776 := root129_rup_cert (2130766843257 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G025082F00LogPositive.lo = N3.frac (1065383421627) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G025082F00LogPositive.hi = N3.frac (2130766843257) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2130766843254 : Int) * 549755813888 = (1065383421627 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082F00LogY) * q11EdgeS004G025082F00LogP6) / ((1 : Rat) - (q11EdgeS004G025082F00LogY ^ 2))))) + ((q11EdgeS004G025082F00LogK : Rat) * L2.lo))) = q11EdgeS004G025082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2130766843257 : Int) * 1099511627776 = (2130766843257 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G025082F00LogY * q11EdgeS004G025082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082F00LogY) * q11EdgeS004G025082F00LogP6) / ((1 : Rat) - (q11EdgeS004G025082F00LogY ^ 2))))) + ((q11EdgeS004G025082F00LogUp - q11EdgeS004G025082F00LogDown) / q11EdgeS004G025082F00LogDown)) + ((q11EdgeS004G025082F00LogK : Rat) * L2.hi))) = q11EdgeS004G025082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G025082F00LogValue : QI := ⟨((1065383421627 : Rat) / 549755813888), ((2130766843257 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G025082F00LogValue_exact : logI q11EdgeS004G025082F00LogArgument = q11EdgeS004G025082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G025082F00LogArgument q11EdgeS004G025082F00LogK q11EdgeS004G025082F00LogPositive q11EdgeS004G025082F00LogValue q11EdgeS004G025082F00LogK_exact q11EdgeS004G025082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F00LogArgument = N3.frac (245866427003063274910829251363959595497110281) (35405502791564920871873344957713282025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (35405502791564920871873344957713282025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35405502791564920871873344957713282024999999 rfl
  have hInt7 : (0 : Int) * 35405502791564920871873344957713282025000000 < (245866427003063274910829251363959595497110281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245866427003063274910829251363959595497110280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G025082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082F00LogPositive.lo = N3.frac (1065383421627) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G025082F00LogPositive.hi = N3.frac (2130766843257) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G025082F00LogValue.lo = N3.frac (1065383421627) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G025082F00LogValue.hi = N3.frac (2130766843257) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1065383421627 : Int) * 549755813888 = (1065383421627 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G025082F00LogPositive.lo = q11EdgeS004G025082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2130766843257 : Int) * 1099511627776 = (2130766843257 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G025082F00LogPositive.hi = q11EdgeS004G025082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G025082F00AtanMagnitude : Rat := ((14864398265060292438909 : Rat) / 4991602069550000000000)
def q11EdgeS004G025082F00AtanReduced : Rat := ((4991602069550000000000 : Rat) / 14864398265060292438909)
def q11EdgeS004G025082F00AtanRatio : Rat := ((5102010013139707561091 : Rat) / 64449195129791169755636)
def q11EdgeS004G025082F00AtanDown : Rat := ((87040952539 : Rat) / 1099511627776)
def q11EdgeS004G025082F00AtanUp : Rat := ((21760238135 : Rat) / 274877906944)
def q11EdgeS004G025082F00AtanIndex : Nat := 1
theorem q11EdgeS004G025082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G025082F00AtanArgument = q11EdgeS004G025082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G025082F00AtanArgument = N3.frac (14864398265060292438909) (4991602069550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt5 : (0 : Int) * 4991602069550000000000 ≤ (14864398265060292438909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14864398265060292438909 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G025082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G025082F00AtanMagnitude = N3.frac (14864398265060292438909) (4991602069550000000000) := rfl
  have hInt8 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14864398265060292438909 : Int) * 4991602069550000000000 = (14864398265060292438909 : Int) * 4991602069550000000000 := rfl
  have hBridge11 : q11EdgeS004G025082F00AtanArgument = q11EdgeS004G025082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G025082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G025082F00AtanMagnitude = q11EdgeS004G025082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G025082F00AtanMagnitude = N3.frac (14864398265060292438909) (4991602069550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt5 : (1 : Int) * 4991602069550000000000 < (14864398265060292438909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9872796195510292438908 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G025082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14864398265060292438909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14864398265060292438909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4991602069550000000000 * (14864398265060292438909 : Int) = (4991602069550000000000 : Int) * 1 * (14864398265060292438909 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G025082F00AtanMagnitude) = N3.frac (4991602069550000000000) (14864398265060292438909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G025082F00AtanReduced = N3.frac (4991602069550000000000) (14864398265060292438909) := rfl
  have hInt14 : (14864398265060292438909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14864398265060292438909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4991602069550000000000 : Int) * 14864398265060292438909 = (4991602069550000000000 : Int) * 14864398265060292438909 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G025082F00AtanMagnitude) = q11EdgeS004G025082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G025082F00AtanIndex_exact : atIdx q11EdgeS004G025082F00AtanReduced = q11EdgeS004G025082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G025082F00AtanReduced = N3.frac (4991602069550000000000) (14864398265060292438909) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (14864398265060292438909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14864398265060292438908 rfl
  have hInt12 : (1 : Int) * 14864398265060292438909 ≤ (4991602069550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25068418291339707561091 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (14864398265060292438909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14864398265060292438908 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (4991602069550000000000 : Int) * 8 < (3 : Int) * 14864398265060292438909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4660378238780877316726 rfl
  have hBridge25 : q11EdgeS004G025082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G025082F00AtanIndex]
theorem q11EdgeS004G025082F00AtanRatio_exact : (q11EdgeS004G025082F00AtanReduced - (q11EdgeS004G025082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G025082F00AtanReduced * ((q11EdgeS004G025082F00AtanIndex : Rat) / 4)) = q11EdgeS004G025082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G025082F00AtanReduced = N3.frac (4991602069550000000000) (14864398265060292438909) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G025082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G025082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G025082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G025082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14864398265060292438909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59457593060241169755636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4991602069550000000000 : Int) * 4 - (1 : Int) * 14864398265060292438909) * (59457593060241169755636 : Int) = (5102010013139707561091 : Int) * 14864398265060292438909 * 4 := rfl
  have hBridge16 : (q11EdgeS004G025082F00AtanReduced - ((q11EdgeS004G025082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (5102010013139707561091) (59457593060241169755636) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14864398265060292438909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14864398265060292438909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4991602069550000000000 : Int) * (1 : Int) * (14864398265060292438909 : Int) = (1247900517387500000000 : Int) * 14864398265060292438909 * 4 := rfl
  have hBridge22 : (q11EdgeS004G025082F00AtanReduced * ((q11EdgeS004G025082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1247900517387500000000) (14864398265060292438909) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14864398265060292438909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14864398265060292438909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 14864398265060292438909 + (1247900517387500000000 : Int) * 1) * (14864398265060292438909 : Int) = (16112298782447792438909 : Int) * 1 * 14864398265060292438909 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G025082F00AtanReduced * ((q11EdgeS004G025082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (16112298782447792438909) (14864398265060292438909) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (59457593060241169755636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14864398265060292438909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64449195129791169755636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16112298782447792438909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5102010013139707561091 : Int) * 14864398265060292438909 * (64449195129791169755636 : Int) = (5102010013139707561091 : Int) * 59457593060241169755636 * (16112298782447792438909 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G025082F00AtanReduced - ((q11EdgeS004G025082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082F00AtanReduced * ((q11EdgeS004G025082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5102010013139707561091) (64449195129791169755636) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G025082F00AtanRatio = N3.frac (5102010013139707561091) (64449195129791169755636) := rfl
  have hInt35 : (64449195129791169755636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (64449195129791169755636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5102010013139707561091 : Int) * 64449195129791169755636 = (5102010013139707561091 : Int) * 64449195129791169755636 := rfl
  have hBridge38 : ((q11EdgeS004G025082F00AtanReduced - ((q11EdgeS004G025082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082F00AtanReduced * ((q11EdgeS004G025082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G025082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G025082F00AtanDown_exact : rdn q11EdgeS004G025082F00AtanRatio = q11EdgeS004G025082F00AtanDown := by
  have hBridge1 : q11EdgeS004G025082F00AtanRatio = N3.frac (5102010013139707561091) (64449195129791169755636) := rfl
  have hInt2 : 0 < (64449195129791169755636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (87040952539 : Int) * 64449195129791169755636 ≤ (5102010013139707561091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7787857314175068703812 rfl
  have hInt4 : (5102010013139707561091 : Int) * 1099511627776 < ((87040952539 : Int)+1) * 64449195129791169755636 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56661337815616101051823 rfl
  have hBridge5 : (rdn q11EdgeS004G025082F00AtanRatio) = N3.frac (87040952539) 1099511627776 := root129_rdn_cert (87040952539 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082F00AtanDown = N3.frac (87040952539) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87040952539 : Int) * 1099511627776 = (87040952539 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G025082F00AtanRatio) = q11EdgeS004G025082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G025082F00AtanUp_exact : rup q11EdgeS004G025082F00AtanRatio = q11EdgeS004G025082F00AtanUp := by
  have hBridge1 : q11EdgeS004G025082F00AtanRatio = N3.frac (5102010013139707561091) (64449195129791169755636) := rfl
  have hInt2 : 0 < (64449195129791169755636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((87040952540 : Int)-1) * 64449195129791169755636 < (5102010013139707561091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7787857314175068703811 rfl
  have hInt4 : (5102010013139707561091 : Int) * 1099511627776 ≤ (87040952540 : Int) * 64449195129791169755636 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56661337815616101051824 rfl
  have hBridge5 : (rup q11EdgeS004G025082F00AtanRatio) = N3.frac (87040952540) 1099511627776 := root129_rup_cert (87040952540 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082F00AtanUp = N3.frac (21760238135) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87040952540 : Int) * 274877906944 = (21760238135 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G025082F00AtanRatio) = q11EdgeS004G025082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G025082F00AtanH0 : Rat := ((8928874994702156095786210573462699814475914464282502949922669619101066727091691901870936532994503259478685213654081726052573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G025082F00AtanH1 : Rat := ((2457829949181940272687943527063583941955340235761818563944573308104877898855326618474486751792235227 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G025082F00AtanH2 : Rat := ((1218970695196684920961606780524355526820434707364883415878645467609534251693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G025082F00AtanH3 : Rat := ((143987036995476074491378561621100880874122050516815 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G025082F00AtanH4 : Rat := ((13229998868990852866849247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G025082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082F00AtanP1 : Rat := ((7576127418896450546521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G025082F00AtanP2 : Rat := ((57397706667354593853561288807913799585203441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G025082F00AtanP3 : Rat := ((434852339264320749533222028290377277212040262696058625789419778761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G025082F00AtanP4 : Rat := ((3294496730671681996874389753407196198357269667373545768073963244184287754827785358240481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G025082F00AtanP5 : Rat := ((24959527012706444927419331582322881345110120740480108057113412972636322567951917453441156582238818963395916601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G025082F00AtanP6 : Rat := ((189096556963651913431374973050593753462563368655749212483831328033275381690752092508904427393117891562784467891555314349066186695121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G025082F00AtanH6_exact : hsum (-q11EdgeS004G025082F00AtanDown ^ 2) 6 0 = q11EdgeS004G025082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G025082F00AtanDown = N3.frac (87040952539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87040952539 : Int) * (87040952539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576127418896450546521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F00AtanDown ^ 2) = (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) := pow_two q11EdgeS004G025082F00AtanDown
  have hBridge8 : (q11EdgeS004G025082F00AtanDown ^ 2) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F00AtanDown ^ 2)) = N3.frac (-7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G025082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G025082F00AtanH5_exact : hsum (-q11EdgeS004G025082F00AtanDown ^ 2) 5 1 = q11EdgeS004G025082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G025082F00AtanDown = N3.frac (87040952539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87040952539 : Int) * (87040952539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576127418896450546521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F00AtanDown ^ 2) = (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) := pow_two q11EdgeS004G025082F00AtanDown
  have hBridge8 : (q11EdgeS004G025082F00AtanDown ^ 2) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F00AtanDown ^ 2)) = N3.frac (-7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7576127418896450546521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F00AtanDown ^ 2)) * q11EdgeS004G025082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082F00AtanDown ^ 2)) * q11EdgeS004G025082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082F00AtanDown ^ 2)) * q11EdgeS004G025082F00AtanH6)) = q11EdgeS004G025082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F00AtanDown ^ 2) 5 0 q11EdgeS004G025082F00AtanH6 q11EdgeS004G025082F00AtanH5 q11EdgeS004G025082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_29b341d1d360795f : q11EdgeS004G025082F00AtanH4 = N3.frac (13229998868990852866849247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G025082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F00AtanH4_exact : hsum (-q11EdgeS004G025082F00AtanDown ^ 2) 4 2 = q11EdgeS004G025082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G025082F00AtanDown = N3.frac (87040952539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87040952539 : Int) * (87040952539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576127418896450546521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F00AtanDown ^ 2) = (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) := pow_two q11EdgeS004G025082F00AtanDown
  have hBridge8 : (q11EdgeS004G025082F00AtanDown ^ 2) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F00AtanDown ^ 2)) = N3.frac (-7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F00AtanH4 = N3.frac (13229998868990852866849247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_29b341d1d360795f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7576127418896450546521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7576127418896450546521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F00AtanDown ^ 2)) * q11EdgeS004G025082F00AtanH5) = N3.frac (-7576127418896450546521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7576127418896450546521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13229998868990852866849247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082F00AtanDown ^ 2)) * q11EdgeS004G025082F00AtanH5)) = N3.frac (13229998868990852866849247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13229998868990852866849247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13229998868990852866849247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082F00AtanDown ^ 2)) * q11EdgeS004G025082F00AtanH5)) = q11EdgeS004G025082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F00AtanDown ^ 2) 4 1 q11EdgeS004G025082F00AtanH5 q11EdgeS004G025082F00AtanH4 q11EdgeS004G025082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_892a2453ab259432 : q11EdgeS004G025082F00AtanH3 = N3.frac (143987036995476074491378561621100880874122050516815) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G025082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F00AtanH3_exact : hsum (-q11EdgeS004G025082F00AtanDown ^ 2) 3 3 = q11EdgeS004G025082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G025082F00AtanDown = N3.frac (87040952539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87040952539 : Int) * (87040952539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576127418896450546521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F00AtanDown ^ 2) = (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) := pow_two q11EdgeS004G025082F00AtanDown
  have hBridge8 : (q11EdgeS004G025082F00AtanDown ^ 2) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F00AtanDown ^ 2)) = N3.frac (-7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F00AtanH3 = N3.frac (143987036995476074491378561621100880874122050516815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_892a2453ab259432
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F00AtanH4 = N3.frac (13229998868990852866849247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_29b341d1d360795f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7576127418896450546521 : Int) * (13229998868990852866849247 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-100232157183330630112319545401591153116467319687 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F00AtanDown ^ 2)) * q11EdgeS004G025082F00AtanH4) = N3.frac (-100232157183330630112319545401591153116467319687) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-100232157183330630112319545401591153116467319687 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143987036995476074491378561621100880874122050516815 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082F00AtanDown ^ 2)) * q11EdgeS004G025082F00AtanH4)) = N3.frac (143987036995476074491378561621100880874122050516815) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143987036995476074491378561621100880874122050516815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143987036995476074491378561621100880874122050516815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082F00AtanDown ^ 2)) * q11EdgeS004G025082F00AtanH4)) = q11EdgeS004G025082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F00AtanDown ^ 2) 3 2 q11EdgeS004G025082F00AtanH4 q11EdgeS004G025082F00AtanH3 q11EdgeS004G025082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_96875b3ffff3ee53 : q11EdgeS004G025082F00AtanH2 = N3.frac (1218970695196684920961606780524355526820434707364883415878645467609534251693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G025082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F00AtanH2_exact : hsum (-q11EdgeS004G025082F00AtanDown ^ 2) 2 4 = q11EdgeS004G025082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G025082F00AtanDown = N3.frac (87040952539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87040952539 : Int) * (87040952539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576127418896450546521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F00AtanDown ^ 2) = (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) := pow_two q11EdgeS004G025082F00AtanDown
  have hBridge8 : (q11EdgeS004G025082F00AtanDown ^ 2) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F00AtanDown ^ 2)) = N3.frac (-7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F00AtanH2 = N3.frac (1218970695196684920961606780524355526820434707364883415878645467609534251693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_96875b3ffff3ee53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F00AtanH3 = N3.frac (143987036995476074491378561621100880874122050516815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_892a2453ab259432
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7576127418896450546521 : Int) * (143987036995476074491378561621100880874122050516815 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1090864138947083887923677498097400929602326633984104419925525977250250615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F00AtanDown ^ 2)) * q11EdgeS004G025082F00AtanH3) = N3.frac (-1090864138947083887923677498097400929602326633984104419925525977250250615) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1090864138947083887923677498097400929602326633984104419925525977250250615 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218970695196684920961606780524355526820434707364883415878645467609534251693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082F00AtanDown ^ 2)) * q11EdgeS004G025082F00AtanH3)) = N3.frac (1218970695196684920961606780524355526820434707364883415878645467609534251693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218970695196684920961606780524355526820434707364883415878645467609534251693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218970695196684920961606780524355526820434707364883415878645467609534251693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082F00AtanDown ^ 2)) * q11EdgeS004G025082F00AtanH3)) = q11EdgeS004G025082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F00AtanDown ^ 2) 2 3 q11EdgeS004G025082F00AtanH3 q11EdgeS004G025082F00AtanH2 q11EdgeS004G025082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f601ffac324220b8 : q11EdgeS004G025082F00AtanH1 = N3.frac (2457829949181940272687943527063583941955340235761818563944573308104877898855326618474486751792235227) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G025082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F00AtanH1_exact : hsum (-q11EdgeS004G025082F00AtanDown ^ 2) 1 5 = q11EdgeS004G025082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G025082F00AtanDown = N3.frac (87040952539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87040952539 : Int) * (87040952539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576127418896450546521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F00AtanDown ^ 2) = (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) := pow_two q11EdgeS004G025082F00AtanDown
  have hBridge8 : (q11EdgeS004G025082F00AtanDown ^ 2) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F00AtanDown ^ 2)) = N3.frac (-7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F00AtanH1 = N3.frac (2457829949181940272687943527063583941955340235761818563944573308104877898855326618474486751792235227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f601ffac324220b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F00AtanH2 = N3.frac (1218970695196684920961606780524355526820434707364883415878645467609534251693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_96875b3ffff3ee53
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7576127418896450546521 : Int) * (1218970695196684920961606780524355526820434707364883415878645467609534251693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9235077306710872478306543562248750410783487560115385344259748929785884421313216802034458619510053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F00AtanDown ^ 2)) * q11EdgeS004G025082F00AtanH2) = N3.frac (-9235077306710872478306543562248750410783487560115385344259748929785884421313216802034458619510053) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9235077306710872478306543562248750410783487560115385344259748929785884421313216802034458619510053 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2457829949181940272687943527063583941955340235761818563944573308104877898855326618474486751792235227 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082F00AtanDown ^ 2)) * q11EdgeS004G025082F00AtanH2)) = N3.frac (2457829949181940272687943527063583941955340235761818563944573308104877898855326618474486751792235227) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2457829949181940272687943527063583941955340235761818563944573308104877898855326618474486751792235227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2457829949181940272687943527063583941955340235761818563944573308104877898855326618474486751792235227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082F00AtanDown ^ 2)) * q11EdgeS004G025082F00AtanH2)) = q11EdgeS004G025082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F00AtanDown ^ 2) 1 4 q11EdgeS004G025082F00AtanH2 q11EdgeS004G025082F00AtanH1 q11EdgeS004G025082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ef79acf6fbce6fb4 : q11EdgeS004G025082F00AtanH0 = N3.frac (8928874994702156095786210573462699814475914464282502949922669619101066727091691901870936532994503259478685213654081726052573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G025082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F00AtanH0_exact : hsum (-q11EdgeS004G025082F00AtanDown ^ 2) 0 6 = q11EdgeS004G025082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G025082F00AtanDown = N3.frac (87040952539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87040952539 : Int) * (87040952539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576127418896450546521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F00AtanDown ^ 2) = (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) := pow_two q11EdgeS004G025082F00AtanDown
  have hBridge8 : (q11EdgeS004G025082F00AtanDown ^ 2) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F00AtanDown ^ 2)) = N3.frac (-7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F00AtanH0 = N3.frac (8928874994702156095786210573462699814475914464282502949922669619101066727091691901870936532994503259478685213654081726052573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ef79acf6fbce6fb4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F00AtanH1 = N3.frac (2457829949181940272687943527063583941955340235761818563944573308104877898855326618474486751792235227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f601ffac324220b8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7576127418896450546521 : Int) * (2457829949181940272687943527063583941955340235761818563944573308104877898855326618474486751792235227 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-18620832868982167371549357527736330076516107870756522035565051312277283196662837520784616121174326446719277231488338495267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F00AtanDown ^ 2)) * q11EdgeS004G025082F00AtanH1) = N3.frac (-18620832868982167371549357527736330076516107870756522035565051312277283196662837520784616121174326446719277231488338495267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-18620832868982167371549357527736330076516107870756522035565051312277283196662837520784616121174326446719277231488338495267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8928874994702156095786210573462699814475914464282502949922669619101066727091691901870936532994503259478685213654081726052573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082F00AtanDown ^ 2)) * q11EdgeS004G025082F00AtanH1)) = N3.frac (8928874994702156095786210573462699814475914464282502949922669619101066727091691901870936532994503259478685213654081726052573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8928874994702156095786210573462699814475914464282502949922669619101066727091691901870936532994503259478685213654081726052573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8928874994702156095786210573462699814475914464282502949922669619101066727091691901870936532994503259478685213654081726052573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082F00AtanDown ^ 2)) * q11EdgeS004G025082F00AtanH1)) = q11EdgeS004G025082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F00AtanDown ^ 2) 0 5 q11EdgeS004G025082F00AtanH1 q11EdgeS004G025082F00AtanH0 q11EdgeS004G025082F00AtanH1_exact hBridge33
theorem q11EdgeS004G025082F00AtanP0_exact : (q11EdgeS004G025082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G025082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G025082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7749579fd8616eb9 : q11EdgeS004G025082F00AtanP1 = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G025082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F00AtanP1_exact : (q11EdgeS004G025082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G025082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G025082F00AtanP1 = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7749579fd8616eb9
  have hBridge2 : q11EdgeS004G025082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082F00AtanDown = N3.frac (87040952539) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87040952539 : Int) * (87040952539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576127418896450546521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F00AtanDown ^ 2) = (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) := pow_two q11EdgeS004G025082F00AtanDown
  have hBridge10 : (q11EdgeS004G025082F00AtanDown ^ 2) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7576127418896450546521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576127418896450546521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F00AtanP0 * (q11EdgeS004G025082F00AtanDown ^ 2)) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7576127418896450546521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7576127418896450546521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F00AtanP0 * (q11EdgeS004G025082F00AtanDown ^ 2)) = q11EdgeS004G025082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F00AtanDown ^ 2) 0 q11EdgeS004G025082F00AtanP0 q11EdgeS004G025082F00AtanP1 q11EdgeS004G025082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bc0d0fc75bfcca98 : q11EdgeS004G025082F00AtanP2 = N3.frac (57397706667354593853561288807913799585203441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G025082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F00AtanP2_exact : (q11EdgeS004G025082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G025082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G025082F00AtanP2 = N3.frac (57397706667354593853561288807913799585203441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bc0d0fc75bfcca98
  have hBridge2 : q11EdgeS004G025082F00AtanP1 = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7749579fd8616eb9
  have hBridge3 : q11EdgeS004G025082F00AtanDown = N3.frac (87040952539) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87040952539 : Int) * (87040952539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576127418896450546521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F00AtanDown ^ 2) = (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) := pow_two q11EdgeS004G025082F00AtanDown
  have hBridge10 : (q11EdgeS004G025082F00AtanDown ^ 2) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7576127418896450546521 : Int) * (7576127418896450546521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (57397706667354593853561288807913799585203441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F00AtanP1 * (q11EdgeS004G025082F00AtanDown ^ 2)) = N3.frac (57397706667354593853561288807913799585203441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57397706667354593853561288807913799585203441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (57397706667354593853561288807913799585203441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F00AtanP1 * (q11EdgeS004G025082F00AtanDown ^ 2)) = q11EdgeS004G025082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F00AtanDown ^ 2) 1 q11EdgeS004G025082F00AtanP1 q11EdgeS004G025082F00AtanP2 q11EdgeS004G025082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1d497c2e5dbe4143 : q11EdgeS004G025082F00AtanP3 = N3.frac (434852339264320749533222028290377277212040262696058625789419778761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G025082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F00AtanP3_exact : (q11EdgeS004G025082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G025082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G025082F00AtanP3 = N3.frac (434852339264320749533222028290377277212040262696058625789419778761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1d497c2e5dbe4143
  have hBridge2 : q11EdgeS004G025082F00AtanP2 = N3.frac (57397706667354593853561288807913799585203441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bc0d0fc75bfcca98
  have hBridge3 : q11EdgeS004G025082F00AtanDown = N3.frac (87040952539) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87040952539 : Int) * (87040952539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576127418896450546521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F00AtanDown ^ 2) = (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) := pow_two q11EdgeS004G025082F00AtanDown
  have hBridge10 : (q11EdgeS004G025082F00AtanDown ^ 2) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57397706667354593853561288807913799585203441 : Int) * (7576127418896450546521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (434852339264320749533222028290377277212040262696058625789419778761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F00AtanP2 * (q11EdgeS004G025082F00AtanDown ^ 2)) = N3.frac (434852339264320749533222028290377277212040262696058625789419778761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (434852339264320749533222028290377277212040262696058625789419778761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (434852339264320749533222028290377277212040262696058625789419778761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F00AtanP2 * (q11EdgeS004G025082F00AtanDown ^ 2)) = q11EdgeS004G025082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F00AtanDown ^ 2) 2 q11EdgeS004G025082F00AtanP2 q11EdgeS004G025082F00AtanP3 q11EdgeS004G025082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c7b0f096e2e8c5bc : q11EdgeS004G025082F00AtanP4 = N3.frac (3294496730671681996874389753407196198357269667373545768073963244184287754827785358240481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G025082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F00AtanP4_exact : (q11EdgeS004G025082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G025082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G025082F00AtanP4 = N3.frac (3294496730671681996874389753407196198357269667373545768073963244184287754827785358240481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c7b0f096e2e8c5bc
  have hBridge2 : q11EdgeS004G025082F00AtanP3 = N3.frac (434852339264320749533222028290377277212040262696058625789419778761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1d497c2e5dbe4143
  have hBridge3 : q11EdgeS004G025082F00AtanDown = N3.frac (87040952539) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87040952539 : Int) * (87040952539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576127418896450546521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F00AtanDown ^ 2) = (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) := pow_two q11EdgeS004G025082F00AtanDown
  have hBridge10 : (q11EdgeS004G025082F00AtanDown ^ 2) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (434852339264320749533222028290377277212040262696058625789419778761 : Int) * (7576127418896450546521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3294496730671681996874389753407196198357269667373545768073963244184287754827785358240481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F00AtanP3 * (q11EdgeS004G025082F00AtanDown ^ 2)) = N3.frac (3294496730671681996874389753407196198357269667373545768073963244184287754827785358240481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3294496730671681996874389753407196198357269667373545768073963244184287754827785358240481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3294496730671681996874389753407196198357269667373545768073963244184287754827785358240481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F00AtanP3 * (q11EdgeS004G025082F00AtanDown ^ 2)) = q11EdgeS004G025082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F00AtanDown ^ 2) 3 q11EdgeS004G025082F00AtanP3 q11EdgeS004G025082F00AtanP4 q11EdgeS004G025082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_46247c9478ba28e8 : q11EdgeS004G025082F00AtanP5 = N3.frac (24959527012706444927419331582322881345110120740480108057113412972636322567951917453441156582238818963395916601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G025082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F00AtanP5_exact : (q11EdgeS004G025082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G025082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G025082F00AtanP5 = N3.frac (24959527012706444927419331582322881345110120740480108057113412972636322567951917453441156582238818963395916601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_46247c9478ba28e8
  have hBridge2 : q11EdgeS004G025082F00AtanP4 = N3.frac (3294496730671681996874389753407196198357269667373545768073963244184287754827785358240481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c7b0f096e2e8c5bc
  have hBridge3 : q11EdgeS004G025082F00AtanDown = N3.frac (87040952539) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87040952539 : Int) * (87040952539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576127418896450546521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F00AtanDown ^ 2) = (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) := pow_two q11EdgeS004G025082F00AtanDown
  have hBridge10 : (q11EdgeS004G025082F00AtanDown ^ 2) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3294496730671681996874389753407196198357269667373545768073963244184287754827785358240481 : Int) * (7576127418896450546521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (24959527012706444927419331582322881345110120740480108057113412972636322567951917453441156582238818963395916601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F00AtanP4 * (q11EdgeS004G025082F00AtanDown ^ 2)) = N3.frac (24959527012706444927419331582322881345110120740480108057113412972636322567951917453441156582238818963395916601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24959527012706444927419331582322881345110120740480108057113412972636322567951917453441156582238818963395916601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (24959527012706444927419331582322881345110120740480108057113412972636322567951917453441156582238818963395916601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F00AtanP4 * (q11EdgeS004G025082F00AtanDown ^ 2)) = q11EdgeS004G025082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F00AtanDown ^ 2) 4 q11EdgeS004G025082F00AtanP4 q11EdgeS004G025082F00AtanP5 q11EdgeS004G025082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c1456f6b60e1a569 : q11EdgeS004G025082F00AtanP6 = N3.frac (189096556963651913431374973050593753462563368655749212483831328033275381690752092508904427393117891562784467891555314349066186695121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G025082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F00AtanP6_exact : (q11EdgeS004G025082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G025082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G025082F00AtanP6 = N3.frac (189096556963651913431374973050593753462563368655749212483831328033275381690752092508904427393117891562784467891555314349066186695121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c1456f6b60e1a569
  have hBridge2 : q11EdgeS004G025082F00AtanP5 = N3.frac (24959527012706444927419331582322881345110120740480108057113412972636322567951917453441156582238818963395916601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_46247c9478ba28e8
  have hBridge3 : q11EdgeS004G025082F00AtanDown = N3.frac (87040952539) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87040952539 : Int) * (87040952539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576127418896450546521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F00AtanDown ^ 2) = (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanDown) := pow_two q11EdgeS004G025082F00AtanDown
  have hBridge10 : (q11EdgeS004G025082F00AtanDown ^ 2) = N3.frac (7576127418896450546521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24959527012706444927419331582322881345110120740480108057113412972636322567951917453441156582238818963395916601 : Int) * (7576127418896450546521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (189096556963651913431374973050593753462563368655749212483831328033275381690752092508904427393117891562784467891555314349066186695121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F00AtanP5 * (q11EdgeS004G025082F00AtanDown ^ 2)) = N3.frac (189096556963651913431374973050593753462563368655749212483831328033275381690752092508904427393117891562784467891555314349066186695121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (189096556963651913431374973050593753462563368655749212483831328033275381690752092508904427393117891562784467891555314349066186695121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (189096556963651913431374973050593753462563368655749212483831328033275381690752092508904427393117891562784467891555314349066186695121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F00AtanP5 * (q11EdgeS004G025082F00AtanDown ^ 2)) = q11EdgeS004G025082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F00AtanDown ^ 2) 5 q11EdgeS004G025082F00AtanP5 q11EdgeS004G025082F00AtanP6 q11EdgeS004G025082F00AtanP5_exact hBridge19
def q11EdgeS004G025082F00AtanSeries : QI := ⟨((12214153773676858072204621106441131639982266300325032723186821766765975885530800828710800964803446542038012665881484421914368950733813146424481940783986574731101 : Rat) / (45045 * 2 ^ 520)), ((12214153773817591297524573909949201208338742743872618797099600596296539322874398302528520807868608558090265968349429430161593168244258592037706722795359780886691 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G025082F00AtanShifted : QI := ⟨((4777039921471709614937229773267425780054125809914638688862811768476921313591254438136009458931288818332265933499313663373339880048403463245831797969768959254339288874067347149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4777039921485130981211985023636369269411867753754876061393241660313613992949714967495515363678422972930512889512186381104451075599043064081966416915922642189684690361834879283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G025082F00AtanPositive : QI := ⟨((18384333056975365948760983604229029187517565060177050496494540666359003161234986685113090584021464378556163936485666713305778139860689031325137355062692301953800229370311132877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18384333056988787315109463794564313532142679068964087470930769878677700767314584644310541662198122815816769343152949607416320180754591603860577069669400688654189222620710385971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G025082F00AtanValue : QI := ⟨((685446063919 : Rat) / 549755813888), ((42840378995 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_2f05d5ac3abaad12 : q11EdgeS004G025082F00AtanSeries.lo = N3.frac (12214153773676858072204621106441131639982266300325032723186821766765975885530800828710800964803446542038012665881484421914368950733813146424481940783986574731101) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f8e8847dd215312d : q11EdgeS004G025082F00AtanSeries.hi = N3.frac (12214153773817591297524573909949201208338742743872618797099600596296539322874398302528520807868608558090265968349429430161593168244258592037706722795359780886691) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F00AtanSeries_exact : atser q11EdgeS004G025082F00AtanRatio = q11EdgeS004G025082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G025082F00AtanRatio q11EdgeS004G025082F00AtanDown q11EdgeS004G025082F00AtanUp q11EdgeS004G025082F00AtanH0 q11EdgeS004G025082F00AtanP6 q11EdgeS004G025082F00AtanSeries
    q11EdgeS004G025082F00AtanDown_exact q11EdgeS004G025082F00AtanUp_exact q11EdgeS004G025082F00AtanH0_exact q11EdgeS004G025082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F00AtanDown = N3.frac (87040952539) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G025082F00AtanUp = N3.frac (21760238135) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G025082F00AtanH0 = N3.frac (8928874994702156095786210573462699814475914464282502949922669619101066727091691901870936532994503259478685213654081726052573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ef79acf6fbce6fb4
  have hBridge7 : q11EdgeS004G025082F00AtanP6 = N3.frac (189096556963651913431374973050593753462563368655749212483831328033275381690752092508904427393117891562784467891555314349066186695121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c1456f6b60e1a569
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (87040952539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87040952539 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G025082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (87040952539 : Int) * (8928874994702156095786210573462699814475914464282502949922669619101066727091691901870936532994503259478685213654081726052573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (777177784640534245174297092415426827438602176044236949952346580036353156837060020331958832071855765756165041563786002280969206311832847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanH0) = N3.frac (777177784640534245174297092415426827438602176044236949952346580036353156837060020331958832071855765756165041563786002280969206311832847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (87040952539 : Int) * (189096556963651913431374973050593753462563368655749212483831328033275381690752092508904427393117891562784467891555314349066186695121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (16459144439961536145096845662809134940904845084445027433291788928225662710461862459282487699611345894748071408435235515150295635099740223862219 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanP6) = N3.frac (16459144439961536145096845662809134940904845084445027433291788928225662710461862459282487699611345894748071408435235515150295635099740223862219) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (16459144439961536145096845662809134940904845084445027433291788928225662710461862459282487699611345894748071408435235515150295635099740223862219 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (16459144439961536145096845662809134940904845084445027433291788928225662710461862459282487699611345894748071408435235515150295635099740223862219 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanP6) / (13 : Rat)) = N3.frac (16459144439961536145096845662809134940904845084445027433291788928225662710461862459282487699611345894748071408435235515150295635099740223862219) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((777177784640534245174297092415426827438602176044236949952346580036353156837060020331958832071855765756165041563786002280969206311832847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (16459144439961536145096845662809134940904845084445027433291788928225662710461862459282487699611345894748071408435235515150295635099740223862219 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12214153773676858072204621106441131639982266300325032723186821766765975885530800828710800964803446542038012665881484421914368950733813146424481940783986574731101 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanH0) - ((q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanP6) / (13 : Rat))) = N3.frac (12214153773676858072204621106441131639982266300325032723186821766765975885530800828710800964803446542038012665881484421914368950733813146424481940783986574731101) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((777177784640534245174297092415426827438602176044236949952346580036353156837060020331958832071855765756165041563786002280969206311832847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (16459144439961536145096845662809134940904845084445027433291788928225662710461862459282487699611345894748071408435235515150295635099740223862219 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12214153773676972134075590039886617161122709567630173193763256970806088597628073432553384465510289369677770972508535026049229406915933137973233181983737939908771 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanH0) + ((q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanP6) / (13 : Rat))) = N3.frac (12214153773676972134075590039886617161122709567630173193763256970806088597628073432553384465510289369677770972508535026049229406915933137973233181983737939908771) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21760238135 : Int) * 1099511627776 - (87040952539 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G025082F00AtanUp - q11EdgeS004G025082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12214153773676972134075590039886617161122709567630173193763256970806088597628073432553384465510289369677770972508535026049229406915933137973233181983737939908771 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12214153773817591297524573909949201208338742743872618797099600596296539322874398302528520807868608558090265968349429430161593168244258592037706722795359780886691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanH0) + ((q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G025082F00AtanUp - q11EdgeS004G025082F00AtanDown)) = N3.frac (12214153773817591297524573909949201208338742743872618797099600596296539322874398302528520807868608558090265968349429430161593168244258592037706722795359780886691) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G025082F00AtanSeries.lo = N3.frac (12214153773676858072204621106441131639982266300325032723186821766765975885530800828710800964803446542038012665881484421914368950733813146424481940783986574731101) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f05d5ac3abaad12
  have hBridge52 : q11EdgeS004G025082F00AtanSeries.hi = N3.frac (12214153773817591297524573909949201208338742743872618797099600596296539322874398302528520807868608558090265968349429430161593168244258592037706722795359780886691) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8e8847dd215312d
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12214153773676858072204621106441131639982266300325032723186821766765975885530800828710800964803446542038012665881484421914368950733813146424481940783986574731101 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12214153773676858072204621106441131639982266300325032723186821766765975885530800828710800964803446542038012665881484421914368950733813146424481940783986574731101 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanH0) - ((q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanP6) / (13 : Rat))) = q11EdgeS004G025082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12214153773817591297524573909949201208338742743872618797099600596296539322874398302528520807868608558090265968349429430161593168244258592037706722795359780886691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12214153773817591297524573909949201208338742743872618797099600596296539322874398302528520807868608558090265968349429430161593168244258592037706722795359780886691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanH0) + ((q11EdgeS004G025082F00AtanDown * q11EdgeS004G025082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G025082F00AtanUp - q11EdgeS004G025082F00AtanDown)) = q11EdgeS004G025082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a9ea3e8223c59a11 : q11EdgeS004G025082F00AtanShifted.lo = N3.frac (4777039921471709614937229773267425780054125809914638688862811768476921313591254438136009458931288818332265933499313663373339880048403463245831797969768959254339288874067347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5dcc66fb92afe650 : q11EdgeS004G025082F00AtanShifted.hi = N3.frac (4777039921485130981211985023636369269411867753754876061393241660313613992949714967495515363678422972930512889512186381104451075599043064081966416915922642189684690361834879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F00AtanShifted_exact : atanS q11EdgeS004G025082F00AtanReduced = q11EdgeS004G025082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G025082F00AtanReduced q11EdgeS004G025082F00AtanRatio q11EdgeS004G025082F00AtanIndex q11EdgeS004G025082F00AtanSeries q11EdgeS004G025082F00AtanShifted
    q11EdgeS004G025082F00AtanIndex_exact q11EdgeS004G025082F00AtanRatio_exact q11EdgeS004G025082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G025082F00AtanSeries.lo = N3.frac (12214153773676858072204621106441131639982266300325032723186821766765975885530800828710800964803446542038012665881484421914368950733813146424481940783986574731101) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f05d5ac3abaad12
  have hBridge9 : q11EdgeS004G025082F00AtanSeries.hi = N3.frac (12214153773817591297524573909949201208338742743872618797099600596296539322874398302528520807868608558090265968349429430161593168244258592037706722795359780886691) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8e8847dd215312d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12214153773676858072204621106441131639982266300325032723186821766765975885530800828710800964803446542038012665881484421914368950733813146424481940783986574731101 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4777039921471709614937229773267425780054125809914638688862811768476921313591254438136009458931288818332265933499313663373339880048403463245831797969768959254339288874067347149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G025082F00AtanSeries.lo) = N3.frac (4777039921471709614937229773267425780054125809914638688862811768476921313591254438136009458931288818332265933499313663373339880048403463245831797969768959254339288874067347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12214153773817591297524573909949201208338742743872618797099600596296539322874398302528520807868608558090265968349429430161593168244258592037706722795359780886691 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4777039921485130981211985023636369269411867753754876061393241660313613992949714967495515363678422972930512889512186381104451075599043064081966416915922642189684690361834879283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G025082F00AtanSeries.hi) = N3.frac (4777039921485130981211985023636369269411867753754876061393241660313613992949714967495515363678422972930512889512186381104451075599043064081966416915922642189684690361834879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G025082F00AtanShifted.lo = N3.frac (4777039921471709614937229773267425780054125809914638688862811768476921313591254438136009458931288818332265933499313663373339880048403463245831797969768959254339288874067347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9ea3e8223c59a11
  have hBridge21 : q11EdgeS004G025082F00AtanShifted.hi = N3.frac (4777039921485130981211985023636369269411867753754876061393241660313613992949714967495515363678422972930512889512186381104451075599043064081966416915922642189684690361834879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5dcc66fb92afe650
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4777039921471709614937229773267425780054125809914638688862811768476921313591254438136009458931288818332265933499313663373339880048403463245831797969768959254339288874067347149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4777039921471709614937229773267425780054125809914638688862811768476921313591254438136009458931288818332265933499313663373339880048403463245831797969768959254339288874067347149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G025082F00AtanSeries.lo) = q11EdgeS004G025082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4777039921485130981211985023636369269411867753754876061393241660313613992949714967495515363678422972930512889512186381104451075599043064081966416915922642189684690361834879283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4777039921485130981211985023636369269411867753754876061393241660313613992949714967495515363678422972930512889512186381104451075599043064081966416915922642189684690361834879283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G025082F00AtanSeries.hi) = q11EdgeS004G025082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G025082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d65469f81a2352b7 : q11EdgeS004G025082F00AtanPositive.lo = N3.frac (18384333056975365948760983604229029187517565060177050496494540666359003161234986685113090584021464378556163936485666713305778139860689031325137355062692301953800229370311132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_50db594cac3e6937 : q11EdgeS004G025082F00AtanPositive.hi = N3.frac (18384333056988787315109463794564313532142679068964087470930769878677700767314584644310541662198122815816769343152949607416320180754591603860577069669400688654189222620710385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F00AtanPositive_exact : atanP q11EdgeS004G025082F00AtanMagnitude = q11EdgeS004G025082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G025082F00AtanMagnitude q11EdgeS004G025082F00AtanReduced q11EdgeS004G025082F00AtanShifted q11EdgeS004G025082F00AtanPositive
    q11EdgeS004G025082F00AtanReduced_exact q11EdgeS004G025082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F00AtanMagnitude = N3.frac (14864398265060292438909) (4991602069550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt7 : (1 : Int) * 4991602069550000000000 < (14864398265060292438909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9872796195510292438908 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G025082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G025082F00AtanShifted.lo = N3.frac (4777039921471709614937229773267425780054125809914638688862811768476921313591254438136009458931288818332265933499313663373339880048403463245831797969768959254339288874067347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9ea3e8223c59a11
  have hBridge24 : q11EdgeS004G025082F00AtanShifted.hi = N3.frac (4777039921485130981211985023636369269411867753754876061393241660313613992949714967495515363678422972930512889512186381104451075599043064081966416915922642189684690361834879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5dcc66fb92afe650
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4777039921485130981211985023636369269411867753754876061393241660313613992949714967495515363678422972930512889512186381104451075599043064081966416915922642189684690361834879283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18384333056975365948760983604229029187517565060177050496494540666359003161234986685113090584021464378556163936485666713305778139860689031325137355062692301953800229370311132877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082F00AtanShifted.hi) = N3.frac (18384333056975365948760983604229029187517565060177050496494540666359003161234986685113090584021464378556163936485666713305778139860689031325137355062692301953800229370311132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4777039921471709614937229773267425780054125809914638688862811768476921313591254438136009458931288818332265933499313663373339880048403463245831797969768959254339288874067347149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18384333056988787315109463794564313532142679068964087470930769878677700767314584644310541662198122815816769343152949607416320180754591603860577069669400688654189222620710385971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082F00AtanShifted.lo) = N3.frac (18384333056988787315109463794564313532142679068964087470930769878677700767314584644310541662198122815816769343152949607416320180754591603860577069669400688654189222620710385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G025082F00AtanPositive.lo = N3.frac (18384333056975365948760983604229029187517565060177050496494540666359003161234986685113090584021464378556163936485666713305778139860689031325137355062692301953800229370311132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d65469f81a2352b7
  have hBridge46 : q11EdgeS004G025082F00AtanPositive.hi = N3.frac (18384333056988787315109463794564313532142679068964087470930769878677700767314584644310541662198122815816769343152949607416320180754591603860577069669400688654189222620710385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50db594cac3e6937
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18384333056975365948760983604229029187517565060177050496494540666359003161234986685113090584021464378556163936485666713305778139860689031325137355062692301953800229370311132877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18384333056975365948760983604229029187517565060177050496494540666359003161234986685113090584021464378556163936485666713305778139860689031325137355062692301953800229370311132877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082F00AtanShifted.hi) = q11EdgeS004G025082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18384333056988787315109463794564313532142679068964087470930769878677700767314584644310541662198122815816769343152949607416320180754591603860577069669400688654189222620710385971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18384333056988787315109463794564313532142679068964087470930769878677700767314584644310541662198122815816769343152949607416320180754591603860577069669400688654189222620710385971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082F00AtanShifted.lo) = q11EdgeS004G025082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G025082F00AtanValue_exact : atanI q11EdgeS004G025082F00AtanArgument = q11EdgeS004G025082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G025082F00AtanArgument q11EdgeS004G025082F00AtanMagnitude q11EdgeS004G025082F00AtanPositive q11EdgeS004G025082F00AtanValue
    q11EdgeS004G025082F00AtanMagnitude_exact q11EdgeS004G025082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F00AtanArgument = N3.frac (14864398265060292438909) (4991602069550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt7 : (0 : Int) * 4991602069550000000000 ≤ (14864398265060292438909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14864398265060292438909 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G025082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082F00AtanPositive.lo = N3.frac (18384333056975365948760983604229029187517565060177050496494540666359003161234986685113090584021464378556163936485666713305778139860689031325137355062692301953800229370311132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d65469f81a2352b7
  have hBridge10 : q11EdgeS004G025082F00AtanPositive.hi = N3.frac (18384333056988787315109463794564313532142679068964087470930769878677700767314584644310541662198122815816769343152949607416320180754591603860577069669400688654189222620710385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50db594cac3e6937
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1370892127838 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18384333056975365948760983604229029187517565060177050496494540666359003161234986685113090584021464378556163936485666713305778139860689031325137355062692301953800229370311132877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13946130199375587173099534517142602349206229931390261532397225725713234372150949662520739861720392844289526668348581373747985133178524711682295128194578448072957197164899991552 rfl
  have hInt13 : (18384333056975365948760983604229029187517565060177050496494540666359003161234986685113090584021464378556163936485666713305778139860689031325137355062692301953800229370311132877 : Int) * 1099511627776 < ((1370892127838 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 798857793892583880374878472217318031953634165010723811830260241875800313753906869950950269161642431596642400304012966113033998932416041326423224331765743927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G025082F00AtanPositive.lo) = N3.frac (1370892127838) 1099511627776 := root129_rdn_cert (1370892127838 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1370892127840 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18384333056988787315109463794564313532142679068964087470930769878677700767314584644310541662198122815816769343152949607416320180754591603860577069669400688654189222620710385971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13958090566902899458863914494351142259062156925265757332143255899017385627083158686192998171610978572374015746258310098822941642662816013812398685963805837213317128443444330495 rfl
  have hInt17 : (18384333056988787315109463794564313532142679068964087470930769878677700767314584644310541662198122815816769343152949607416320180754591603860577069669400688654189222620710385971 : Int) * 1099511627776 ≤ (1370892127840 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 786897426365271594610498495008778122097707171135228012084230068571649058821697846278691959271056703512153322394284241038077489448124739196319666562538354786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G025082F00AtanPositive.hi) = N3.frac (1370892127840) 1099511627776 := root129_rup_cert (1370892127840 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G025082F00AtanValue.lo = N3.frac (685446063919) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G025082F00AtanValue.hi = N3.frac (42840378995) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1370892127838 : Int) * 549755813888 = (685446063919 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G025082F00AtanPositive.lo) = q11EdgeS004G025082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1370892127840 : Int) * 34359738368 = (42840378995 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G025082F00AtanPositive.hi) = q11EdgeS004G025082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G025082F00 : EV := ⟨⟨((266192607587 : Rat) / 274877906944), ((532385215177 : Rat) / 549755813888)⟩, ⟨((1065383421627 : Rat) / 1099511627776), ((2130766843257 : Rat) / 2199023255552)⟩, ⟨((685446063919 : Rat) / 549755813888), ((42840378995 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS004G025082F00AtU_exact : edge q11EdgeS004G025082F00U q11EdgeS004G025082Y = q11EdgeS004G025082F00 := by
  refine q11Edge082_exact q11EdgeS004G025082F00U q11EdgeS004G025082Y q11EdgeS004G025082F00LogArgument q11EdgeS004G025082F00AtanArgument q11EdgeS004G025082F00LogValue q11EdgeS004G025082F00AtanValue q11EdgeS004G025082F00
    q11EdgeS004G025082F00LogArgument_exact q11EdgeS004G025082F00AtanArgument_exact q11EdgeS004G025082F00LogValue_exact q11EdgeS004G025082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F00U = N3.frac (14864398265060292438909) (5950252330075164205000) := rfl
  have hBridge5 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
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
  have hInt17 : 0 < (5950252330075164205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5950252330075164204999 rfl
  have hInt18 : (0 : Int) * 5950252330075164205000 ≤ (14864398265060292438909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14864398265060292438909 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G025082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1190050466015032841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190050466015032840 rfl
  have hInt22 : (0 : Int) * 1190050466015032841 ≤ (998320413910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 998320413910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G025082F00LogValue.lo = N3.frac (1065383421627) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G025082F00LogValue.hi = N3.frac (2130766843257) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1065383421627 : Int) * (1099511627776 : Int) = (1065383421627 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F00LogValue.lo) = N3.frac (1065383421627) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2130766843257 : Int) * (2199023255552 : Int) = (2130766843257 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F00LogValue.hi) = N3.frac (2130766843257) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G025082F00AtanValue.lo = N3.frac (685446063919) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G025082F00AtanValue.hi = N3.frac (42840378995) (34359738368) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1065383421627 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-34128206149 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F00LogValue.lo) - (1 : Rat)) = N3.frac (-34128206149) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6542371625118880635470038958080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14864398265060292438909 : Int) * (-34128206149 : Int) * (6542371625118880635470038958080000 : Int) = (-507295248270815604269312340651441 : Int) * 5950252330075164205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F00LogValue.lo) - (1 : Rat))) = N3.frac (-507295248270815604269312340651441) (6542371625118880635470038958080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5111227832124125496460967936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (998320413910000000 : Int) * (685446063919 : Int) * (5111227832124125496460967936 : Int) = (5346053111285909349322578125 : Int) * 1190050466015032841 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G025082Y * q11EdgeS004G025082F00AtanValue.lo) = N3.frac (5346053111285909349322578125) (5111227832124125496460967936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6542371625118880635470038958080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5111227832124125496460967936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6542371625118880635470038958080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-507295248270815604269312340651441 : Int) * 5111227832124125496460967936 + (5346053111285909349322578125 : Int) * 6542371625118880635470038958080000) * (6542371625118880635470038958080000 : Int) = (6335652734175148362863587659348559 : Int) * 6542371625118880635470038958080000 * 5111227832124125496460967936 := rfl
  have hBridge57 : ((q11EdgeS004G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F00AtanValue.lo)) = N3.frac (6335652734175148362863587659348559) (6542371625118880635470038958080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2130766843257 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-68256412295 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F00LogValue.hi) - (1 : Rat)) = N3.frac (-68256412295) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2616948650047552254188015583232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14864398265060292438909 : Int) * (-68256412295 : Int) * (2616948650047552254188015583232000 : Int) = (-202918099299407602748688760797231 : Int) * 5950252330075164205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F00LogValue.hi) - (1 : Rat))) = N3.frac (-202918099299407602748688760797231) (2616948650047552254188015583232000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (319451739507757843528810496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (998320413910000000 : Int) * (42840378995 : Int) * (319451739507757843528810496 : Int) = (334128319455856795472265625 : Int) * 1190050466015032841 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS004G025082Y * q11EdgeS004G025082F00AtanValue.hi) = N3.frac (334128319455856795472265625) (319451739507757843528810496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2616948650047552254188015583232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (319451739507757843528810496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2616948650047552254188015583232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-202918099299407602748688760797231 : Int) * 319451739507757843528810496 + (334128319455856795472265625 : Int) * 2616948650047552254188015583232000) * (2616948650047552254188015583232000 : Int) = (2534261093682971265760111239202769 : Int) * 2616948650047552254188015583232000 * 319451739507757843528810496 := rfl
  have hBridge77 : ((q11EdgeS004G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F00AtanValue.hi)) = N3.frac (2534261093682971265760111239202769) (2616948650047552254188015583232000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6542371625118880635470038958080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1064770430348 : Int) * 6542371625118880635470038958080000 ≤ (6335652734175148362863587659348559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2007740248967681314432758038134784 rfl
  have hInt80 : (6335652734175148362863587659348559 : Int) * 1099511627776 < ((1064770430348 : Int)+1) * 6542371625118880635470038958080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4534631376151199321037280919945215 rfl
  have hBridge81 : (rdn ((q11EdgeS004G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F00AtanValue.lo))) = N3.frac (1064770430348) 1099511627776 := root129_rdn_cert (1064770430348 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2616948650047552254188015583232000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1064770430354 : Int)-1) * 2616948650047552254188015583232000 < (2534261093682971265760111239202769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1915159702106403413662117075615743 rfl
  have hInt84 : (2534261093682971265760111239202769 : Int) * 1099511627776 ≤ (1064770430354 : Int) * 2616948650047552254188015583232000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 701788947941148840525898507616256 rfl
  have hBridge85 : (rup ((q11EdgeS004G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F00AtanValue.hi))) = N3.frac (1064770430354) 1099511627776 := root129_rup_cert (1064770430354 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G025082F00.g.lo = N3.frac (266192607587) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1064770430348 : Int) * 274877906944 = (266192607587 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F00AtanValue.lo))) = q11EdgeS004G025082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G025082F00.g.hi = N3.frac (532385215177) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1064770430354 : Int) * 549755813888 = (532385215177 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F00AtanValue.hi))) = q11EdgeS004G025082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G025082F00.l.lo = N3.frac (1065383421627) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1065383421627 : Int) * 1099511627776 = (1065383421627 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F00LogValue.lo) = q11EdgeS004G025082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G025082F00.l.hi = N3.frac (2130766843257) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2130766843257 : Int) * 2199023255552 = (2130766843257 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F00LogValue.hi) = q11EdgeS004G025082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G025082F00.a.lo = N3.frac (685446063919) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (685446063919 : Int) * 549755813888 = (685446063919 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G025082F00AtanValue.lo = q11EdgeS004G025082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G025082F00.a.hi = N3.frac (42840378995) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (42840378995 : Int) * 34359738368 = (42840378995 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS004G025082F00AtanValue.hi = q11EdgeS004G025082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G025082F00_exact : edge (q11EdgeS004G025082X + frequencyEdge 0) q11EdgeS004G025082Y = q11EdgeS004G025082F00 := by
  rw [q11EdgeS004G025082F00U_exact]
  exact q11EdgeS004G025082F00AtU_exact

end Li2Lean.P0.Q11Data
end
