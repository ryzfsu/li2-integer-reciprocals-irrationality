/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G024.Coordinates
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
def q11EdgeS003G024082P03U : Rat := ((2204517227842938023919 : Rat) / 1278680046642236811250)
def q11EdgeS003G024082P03LogArgument : Rat := ((5047897498602004897101247867394468616118561 : Rat) / 1635022661680992907116554756724568126562500)
def q11EdgeS003G024082P03AtanArgument : Rat := ((2204517227842938023919 : Rat) / 433591156212500000000)
theorem q11EdgeS003G024082P03U_exact : q11EdgeS003G024082X - pinnedEdge 3 = q11EdgeS003G024082P03U := by
  have hBridge1 : q11EdgeS003G024082X = N3.frac (12014769027977344123801) (5114720186568947245000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1278680046642236811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12014769027977344123801 : Int) * 32 - (20 : Int) * 5114720186568947245000) * (1278680046642236811250 : Int) = (2204517227842938023919 : Int) * 5114720186568947245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G024082X - pinnedEdge 3) = N3.frac (2204517227842938023919) (1278680046642236811250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G024082P03U = N3.frac (2204517227842938023919) (1278680046642236811250) := rfl
  have hInt9 : (1278680046642236811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1278680046642236811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2204517227842938023919 : Int) * 1278680046642236811250 = (2204517227842938023919 : Int) * 1278680046642236811250 := rfl
  have hBridge12 : (q11EdgeS003G024082X - pinnedEdge 3) = q11EdgeS003G024082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G024082P03LogArgument_exact : q11EdgeS003G024082P03U ^ 2 + q11EdgeS003G024082Y ^ 2 = q11EdgeS003G024082P03LogArgument := by
  have hBridge1 : q11EdgeS003G024082P03U = N3.frac (2204517227842938023919) (1278680046642236811250) := rfl
  have hInt2 : (1278680046642236811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1278680046642236811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1635022661680992907116554756724568126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2204517227842938023919 : Int) * (2204517227842938023919 : Int) * (1635022661680992907116554756724568126562500 : Int) = (4859896207856312319756091617394468616118561 : Int) * 1278680046642236811250 * 1278680046642236811250 := rfl
  have hBridge6 : (q11EdgeS003G024082P03U * q11EdgeS003G024082P03U) = N3.frac (4859896207856312319756091617394468616118561) (1635022661680992907116554756724568126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P03U ^ 2) = (q11EdgeS003G024082P03U * q11EdgeS003G024082P03U) := pow_two q11EdgeS003G024082P03U
  have hBridge8 : (q11EdgeS003G024082P03U ^ 2) = N3.frac (4859896207856312319756091617394468616118561) (1635022661680992907116554756724568126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
  have hInt10 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1046414503475835460554595044303723601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (346872924970000000 : Int) * (346872924970000000 : Int) * (1046414503475835460554595044303723601 : Int) = (120320826077243249500900000000000000 : Int) * 1022944037313789449 * 1022944037313789449 := rfl
  have hBridge14 : (q11EdgeS003G024082Y * q11EdgeS003G024082Y) = N3.frac (120320826077243249500900000000000000) (1046414503475835460554595044303723601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G024082Y ^ 2) = (q11EdgeS003G024082Y * q11EdgeS003G024082Y) := pow_two q11EdgeS003G024082Y
  have hBridge16 : (q11EdgeS003G024082Y ^ 2) = N3.frac (120320826077243249500900000000000000) (1046414503475835460554595044303723601) := hBridge15.trans hBridge14
  have hInt17 : (1635022661680992907116554756724568126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1046414503475835460554595044303723601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1635022661680992907116554756724568126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4859896207856312319756091617394468616118561 : Int) * 1046414503475835460554595044303723601 + (120320826077243249500900000000000000 : Int) * 1635022661680992907116554756724568126562500) * (1635022661680992907116554756724568126562500 : Int) = (5047897498602004897101247867394468616118561 : Int) * 1635022661680992907116554756724568126562500 * 1046414503475835460554595044303723601 := rfl
  have hBridge21 : ((q11EdgeS003G024082P03U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = N3.frac (5047897498602004897101247867394468616118561) (1635022661680992907116554756724568126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G024082P03LogArgument = N3.frac (5047897498602004897101247867394468616118561) (1635022661680992907116554756724568126562500) := rfl
  have hInt23 : (1635022661680992907116554756724568126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1635022661680992907116554756724568126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5047897498602004897101247867394468616118561 : Int) * 1635022661680992907116554756724568126562500 = (5047897498602004897101247867394468616118561 : Int) * 1635022661680992907116554756724568126562500 := rfl
  have hBridge26 : ((q11EdgeS003G024082P03U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = q11EdgeS003G024082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G024082P03AtanArgument_exact : q11EdgeS003G024082P03U / q11EdgeS003G024082Y = q11EdgeS003G024082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G024082P03U = N3.frac (2204517227842938023919) (1278680046642236811250) := rfl
  have hBridge2 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
  have hInt3 : (1278680046642236811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (433591156212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (346872924970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2204517227842938023919 : Int) * 1022944037313789449 * (433591156212500000000 : Int) = (2204517227842938023919 : Int) * 1278680046642236811250 * (346872924970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G024082P03U / q11EdgeS003G024082Y) = N3.frac (2204517227842938023919) (433591156212500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G024082P03AtanArgument = N3.frac (2204517227842938023919) (433591156212500000000) := rfl
  have hInt10 : (433591156212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (433591156212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2204517227842938023919 : Int) * 433591156212500000000 = (2204517227842938023919 : Int) * 433591156212500000000 := rfl
  have hBridge13 : (q11EdgeS003G024082P03U / q11EdgeS003G024082Y) = q11EdgeS003G024082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G024082P03LogK : Int := 2
def q11EdgeS003G024082P03LogDown : Rat := ((424323017473 : Rat) / 549755813888)
def q11EdgeS003G024082P03LogUp : Rat := ((848646034947 : Rat) / 1099511627776)
def q11EdgeS003G024082P03LogY : Rat := ((-125432796415 : Rat) / 974078831361)
theorem q11EdgeS003G024082P03LogK_exact : logRed q11EdgeS003G024082P03LogArgument = q11EdgeS003G024082P03LogK := by
  have hBridge1 : q11EdgeS003G024082P03LogArgument = N3.frac (5047897498602004897101247867394468616118561) (1635022661680992907116554756724568126562500) := rfl
  have hInt2 : (1635022661680992907116554756724568126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (28896860499440911322563291517083318824041 : Int) * 5047897498602004897101247867394468616118561 + (-89214904020112624817461931066107433129026 : Int) * 1635022661680992907116554756724568126562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G024082P03LogArgument.num = (5047897498602004897101247867394468616118561 : Int) ∧ q11EdgeS003G024082P03LogArgument.den = (1635022661680992907116554756724568126562500 : Nat) := N3.canonical hInt2 (28896860499440911322563291517083318824041) (-89214904020112624817461931066107433129026) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5047897498602004897101247867394468616118561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5047897498602004897101247867394468616118561 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5047897498602004897101247867394468616118561 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1635022661680992907116554756724568126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1635022661680992907116554756724568126562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1635022661680992907116554756724568126562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1635022661680992907116554756724568126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3270045323361985814233109513449136253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5047897498602004897101247867394468616118561 : Int) * 1 * (3270045323361985814233109513449136253125000 : Int) = (5047897498602004897101247867394468616118561 : Int) * 1635022661680992907116554756724568126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G024082P03LogArgument / pow2z (1 : Int)) = N3.frac (5047897498602004897101247867394468616118561) (3270045323361985814233109513449136253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3270045323361985814233109513449136253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3270045323361985814233109513449136253124999 rfl
  have hInt41 : (4 : Int) * 3270045323361985814233109513449136253125000 < (5047897498602004897101247867394468616118561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2063511202358071434371305548386860835855682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G024082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G024082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G024082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5047897498602004897101247867394468616118561 : Int) - (Nat.log2 1635022661680992907116554756724568126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G024082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G024082P03LogDown_exact : rdn (q11EdgeS003G024082P03LogArgument / pow2z q11EdgeS003G024082P03LogK) = q11EdgeS003G024082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G024082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G024082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P03LogArgument = N3.frac (5047897498602004897101247867394468616118561) (1635022661680992907116554756724568126562500) := rfl
  have hInt10 : (1635022661680992907116554756724568126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6540090646723971628466219026898272506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5047897498602004897101247867394468616118561 : Int) * 1 * (6540090646723971628466219026898272506250000 : Int) = (5047897498602004897101247867394468616118561 : Int) * 1635022661680992907116554756724568126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P03LogArgument / pow2z q11EdgeS003G024082P03LogK) = N3.frac (5047897498602004897101247867394468616118561) (6540090646723971628466219026898272506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6540090646723971628466219026898272506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (848646034946 : Int) * 6540090646723971628466219026898272506250000 ≤ (5047897498602004897101247867394468616118561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4569721761660985878139300680996572704250336 rfl
  have hInt18 : (5047897498602004897101247867394468616118561 : Int) * 1099511627776 < ((848646034946 : Int)+1) * 6540090646723971628466219026898272506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1970368885062985750326918345901699801999663 rfl
  have hBridge19 : (rdn (q11EdgeS003G024082P03LogArgument / pow2z q11EdgeS003G024082P03LogK)) = N3.frac (848646034946) 1099511627776 := root129_rdn_cert (848646034946 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082P03LogDown = N3.frac (424323017473) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (848646034946 : Int) * 549755813888 = (424323017473 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G024082P03LogArgument / pow2z q11EdgeS003G024082P03LogK)) = q11EdgeS003G024082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082P03LogUp_exact : rup (q11EdgeS003G024082P03LogArgument / pow2z q11EdgeS003G024082P03LogK) = q11EdgeS003G024082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G024082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G024082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P03LogArgument = N3.frac (5047897498602004897101247867394468616118561) (1635022661680992907116554756724568126562500) := rfl
  have hInt10 : (1635022661680992907116554756724568126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6540090646723971628466219026898272506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5047897498602004897101247867394468616118561 : Int) * 1 * (6540090646723971628466219026898272506250000 : Int) = (5047897498602004897101247867394468616118561 : Int) * 1635022661680992907116554756724568126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P03LogArgument / pow2z q11EdgeS003G024082P03LogK) = N3.frac (5047897498602004897101247867394468616118561) (6540090646723971628466219026898272506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6540090646723971628466219026898272506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((848646034947 : Int)-1) * 6540090646723971628466219026898272506250000 < (5047897498602004897101247867394468616118561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4569721761660985878139300680996572704250335 rfl
  have hInt18 : (5047897498602004897101247867394468616118561 : Int) * 1099511627776 ≤ (848646034947 : Int) * 6540090646723971628466219026898272506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1970368885062985750326918345901699801999664 rfl
  have hBridge19 : (rup (q11EdgeS003G024082P03LogArgument / pow2z q11EdgeS003G024082P03LogK)) = N3.frac (848646034947) 1099511627776 := root129_rup_cert (848646034947 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082P03LogUp = N3.frac (848646034947) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (848646034947 : Int) * 1099511627776 = (848646034947 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G024082P03LogArgument / pow2z q11EdgeS003G024082P03LogK)) = q11EdgeS003G024082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082P03LogY_exact : logCoordinate q11EdgeS003G024082P03LogDown = q11EdgeS003G024082P03LogY := by
  have hBridge1 : q11EdgeS003G024082P03LogDown = N3.frac (424323017473) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((424323017473 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-125432796415 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G024082P03LogDown - (1 : Rat)) = N3.frac (-125432796415) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((424323017473 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (974078831361 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G024082P03LogDown + (1 : Rat)) = N3.frac (974078831361) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-125432796415 : Int) * 549755813888 * (974078831361 : Int) = (-125432796415 : Int) * 549755813888 * (974078831361 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G024082P03LogDown - (1 : Rat)) / (q11EdgeS003G024082P03LogDown + (1 : Rat))) = N3.frac (-125432796415) (974078831361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G024082P03LogDown = ((q11EdgeS003G024082P03LogDown - (1 : Rat)) / (q11EdgeS003G024082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G024082P03LogDown = N3.frac (-125432796415) (974078831361) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G024082P03LogY = N3.frac (-125432796415) (974078831361) := rfl
  have hInt23 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-125432796415 : Int) * 974078831361 = (-125432796415 : Int) * 974078831361 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G024082P03LogDown = q11EdgeS003G024082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G024082P03LogH0 : Rat := ((6616177831015478440190472751769247349042759654049778146974454142752376503816372804575835549535527500405798385859555031228 : Rat) / 6579445131484290293601942575430056858955226193433786363826842681675072873199373040232868256013344341989621223851931561253)
def q11EdgeS003G024082P03LogH1 : Rat := ((2334697601572689280174307712782894953676175993688327678512737811255200761567664418574416905130391 : Rat) / 6934274965234969708958877575484966877096902147484947112575826742806643862170623925459562524147493)
def q11EdgeS003G024082P03LogH2 : Rat := ((7395932619008709920649812903904719180453233885427680631860979601428371808 : Rat) / 36541203956082607756378165017835807571565577274285208999180437712352564665)
def q11EdgeS003G024082P03LogH3 : Rat := ((1114722863480898167554146545103434132597431480639 : Rat) / 7702374614530628758518624923304285743002383393573)
def q11EdgeS003G024082P03LogH4 : Rat := ((130601552401359355307476 : Rat) / 1159680585195747360915059)
def q11EdgeS003G024082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082P03LogP1 : Rat := ((15733386416486836852225 : Rat) / 948829569705611477112321)
def q11EdgeS003G024082P03LogP2 : Rat := ((247539448130492509691447038871884346487450625 : Rat) / 900277552347735828917761354671929502428850007041)
def q11EdgeS003G024082P03LogP3 : Rat := ((3894633790760938773098523827227453523758378368143911697740108890625 : Rat) / 854209962609723298201048013403953943231403105113160729850971271197852161)
def q11EdgeS003G024082P03LogP4 : Rat := ((61275778380748791651339195732733987062812976706152680614545441304846355008440611812890625 : Rat) / 810499671261230225722466210121619505115222328926812000171200528379997334539423575703065749575681)
def q11EdgeS003G024082P03LogP5 : Rat := ((964075499235330821540114759615772412351868793112040751736381398061026038050987983349236583829590822553212890625 : Rat) / 769026054329332631719707573751565087410351113518234769797942651104878647516809835871374211741819468544241441748927065601)
def q11EdgeS003G024082P03LogP6 : Rat := ((15168172364136919816240335609685011747981048273454674841742487182569698428937788087424619115859772557725396462377023451232168212890625 : Rat) / 729674660221704875145426284149098096613328319958778266749410492505922334106561417719646377949768842756406265310483221950059188871678739612369921)
theorem q11EdgeS003G024082P03LogH6_exact : hsum (q11EdgeS003G024082P03LogY ^ 2) 6 0 = q11EdgeS003G024082P03LogH6 := by
  have hBridge1 : q11EdgeS003G024082P03LogY = N3.frac (-125432796415) (974078831361) := rfl
  have hInt2 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-125432796415 : Int) * (-125432796415 : Int) * (948829569705611477112321 : Int) = (15733386416486836852225 : Int) * 974078831361 * 974078831361 := rfl
  have hBridge6 : (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) = N3.frac (15733386416486836852225) (948829569705611477112321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P03LogY ^ 2) = (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) := pow_two q11EdgeS003G024082P03LogY
  have hBridge8 : (q11EdgeS003G024082P03LogY ^ 2) = N3.frac (15733386416486836852225) (948829569705611477112321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G024082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G024082P03LogH5_exact : hsum (q11EdgeS003G024082P03LogY ^ 2) 5 1 = q11EdgeS003G024082P03LogH5 := by
  have hBridge1 : q11EdgeS003G024082P03LogY = N3.frac (-125432796415) (974078831361) := rfl
  have hInt2 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-125432796415 : Int) * (-125432796415 : Int) * (948829569705611477112321 : Int) = (15733386416486836852225 : Int) * 974078831361 * 974078831361 := rfl
  have hBridge6 : (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) = N3.frac (15733386416486836852225) (948829569705611477112321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P03LogY ^ 2) = (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) := pow_two q11EdgeS003G024082P03LogY
  have hBridge8 : (q11EdgeS003G024082P03LogY ^ 2) = N3.frac (15733386416486836852225) (948829569705611477112321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15733386416486836852225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 948829569705611477112321 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G024082P03LogY ^ 2) * q11EdgeS003G024082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082P03LogY ^ 2) * q11EdgeS003G024082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082P03LogY ^ 2) * q11EdgeS003G024082P03LogH6)) = q11EdgeS003G024082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P03LogY ^ 2) 5 0 q11EdgeS003G024082P03LogH6 q11EdgeS003G024082P03LogH5 q11EdgeS003G024082P03LogH6_exact hBridge32
theorem q11EdgeS003G024082P03LogH4_exact : hsum (q11EdgeS003G024082P03LogY ^ 2) 4 2 = q11EdgeS003G024082P03LogH4 := by
  have hBridge1 : q11EdgeS003G024082P03LogY = N3.frac (-125432796415) (974078831361) := rfl
  have hInt2 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-125432796415 : Int) * (-125432796415 : Int) * (948829569705611477112321 : Int) = (15733386416486836852225 : Int) * 974078831361 * 974078831361 := rfl
  have hBridge6 : (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) = N3.frac (15733386416486836852225) (948829569705611477112321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P03LogY ^ 2) = (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) := pow_two q11EdgeS003G024082P03LogY
  have hBridge8 : (q11EdgeS003G024082P03LogY ^ 2) = N3.frac (15733386416486836852225) (948829569705611477112321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P03LogH4 = N3.frac (130601552401359355307476) (1159680585195747360915059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10437125266761726248235531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15733386416486836852225 : Int) * (1 : Int) * (10437125266761726248235531 : Int) = (15733386416486836852225 : Int) * 948829569705611477112321 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G024082P03LogY ^ 2) * q11EdgeS003G024082P03LogH5) = N3.frac (15733386416486836852225) (10437125266761726248235531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10437125266761726248235531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1159680585195747360915059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10437125266761726248235531 + (15733386416486836852225 : Int) * 9) * (1159680585195747360915059 : Int) = (130601552401359355307476 : Int) * 9 * 10437125266761726248235531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082P03LogY ^ 2) * q11EdgeS003G024082P03LogH5)) = N3.frac (130601552401359355307476) (1159680585195747360915059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1159680585195747360915059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1159680585195747360915059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130601552401359355307476 : Int) * 1159680585195747360915059 = (130601552401359355307476 : Int) * 1159680585195747360915059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082P03LogY ^ 2) * q11EdgeS003G024082P03LogH5)) = q11EdgeS003G024082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P03LogY ^ 2) 4 1 q11EdgeS003G024082P03LogH5 q11EdgeS003G024082P03LogH4 q11EdgeS003G024082P03LogH5_exact hBridge32
theorem q11EdgeS003G024082P03LogH3_exact : hsum (q11EdgeS003G024082P03LogY ^ 2) 3 3 = q11EdgeS003G024082P03LogH3 := by
  have hBridge1 : q11EdgeS003G024082P03LogY = N3.frac (-125432796415) (974078831361) := rfl
  have hInt2 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-125432796415 : Int) * (-125432796415 : Int) * (948829569705611477112321 : Int) = (15733386416486836852225 : Int) * 974078831361 * 974078831361 := rfl
  have hBridge6 : (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) = N3.frac (15733386416486836852225) (948829569705611477112321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P03LogY ^ 2) = (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) := pow_two q11EdgeS003G024082P03LogY
  have hBridge8 : (q11EdgeS003G024082P03LogY ^ 2) = N3.frac (15733386416486836852225) (948829569705611477112321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P03LogH3 = N3.frac (1114722863480898167554146545103434132597431480639) (7702374614530628758518624923304285743002383393573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P03LogH4 = N3.frac (130601552401359355307476) (1159680585195747360915059) := rfl
  have hInt19 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1159680585195747360915059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1100339230647232679788374989043469391857483341939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15733386416486836852225 : Int) * (130601552401359355307476 : Int) * (1100339230647232679788374989043469391857483341939 : Int) = (2054804690523641109395936579994962962849734100 : Int) * 948829569705611477112321 * 1159680585195747360915059 := rfl
  have hBridge23 : ((q11EdgeS003G024082P03LogY ^ 2) * q11EdgeS003G024082P03LogH4) = N3.frac (2054804690523641109395936579994962962849734100) (1100339230647232679788374989043469391857483341939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1100339230647232679788374989043469391857483341939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7702374614530628758518624923304285743002383393573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1100339230647232679788374989043469391857483341939 + (2054804690523641109395936579994962962849734100 : Int) * 7) * (7702374614530628758518624923304285743002383393573 : Int) = (1114722863480898167554146545103434132597431480639 : Int) * 7 * 1100339230647232679788374989043469391857483341939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082P03LogY ^ 2) * q11EdgeS003G024082P03LogH4)) = N3.frac (1114722863480898167554146545103434132597431480639) (7702374614530628758518624923304285743002383393573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7702374614530628758518624923304285743002383393573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7702374614530628758518624923304285743002383393573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1114722863480898167554146545103434132597431480639 : Int) * 7702374614530628758518624923304285743002383393573 = (1114722863480898167554146545103434132597431480639 : Int) * 7702374614530628758518624923304285743002383393573 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082P03LogY ^ 2) * q11EdgeS003G024082P03LogH4)) = q11EdgeS003G024082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P03LogY ^ 2) 3 2 q11EdgeS003G024082P03LogH4 q11EdgeS003G024082P03LogH3 q11EdgeS003G024082P03LogH4_exact hBridge32
theorem q11EdgeS003G024082P03LogH2_exact : hsum (q11EdgeS003G024082P03LogY ^ 2) 2 4 = q11EdgeS003G024082P03LogH2 := by
  have hBridge1 : q11EdgeS003G024082P03LogY = N3.frac (-125432796415) (974078831361) := rfl
  have hInt2 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-125432796415 : Int) * (-125432796415 : Int) * (948829569705611477112321 : Int) = (15733386416486836852225 : Int) * 974078831361 * 974078831361 := rfl
  have hBridge6 : (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) = N3.frac (15733386416486836852225) (948829569705611477112321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P03LogY ^ 2) = (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) := pow_two q11EdgeS003G024082P03LogY
  have hBridge8 : (q11EdgeS003G024082P03LogY ^ 2) = N3.frac (15733386416486836852225) (948829569705611477112321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P03LogH2 = N3.frac (7395932619008709920649812903904719180453233885427680631860979601428371808) (36541203956082607756378165017835807571565577274285208999180437712352564665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P03LogH3 = N3.frac (1114722863480898167554146545103434132597431480639) (7702374614530628758518624923304285743002383393573) := rfl
  have hInt19 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7702374614530628758518624923304285743002383393573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7308240791216521551275633003567161514313115454857041799836087542470512933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15733386416486836852225 : Int) * (1114722863480898167554146545103434132597431480639 : Int) * (7308240791216521551275633003567161514313115454857041799836087542470512933 : Int) = (17538365558437673874835980067511533228023686114127766404978411791571775 : Int) * 948829569705611477112321 * 7702374614530628758518624923304285743002383393573 := rfl
  have hBridge23 : ((q11EdgeS003G024082P03LogY ^ 2) * q11EdgeS003G024082P03LogH3) = N3.frac (17538365558437673874835980067511533228023686114127766404978411791571775) (7308240791216521551275633003567161514313115454857041799836087542470512933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7308240791216521551275633003567161514313115454857041799836087542470512933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36541203956082607756378165017835807571565577274285208999180437712352564665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7308240791216521551275633003567161514313115454857041799836087542470512933 + (17538365558437673874835980067511533228023686114127766404978411791571775 : Int) * 5) * (36541203956082607756378165017835807571565577274285208999180437712352564665 : Int) = (7395932619008709920649812903904719180453233885427680631860979601428371808 : Int) * 5 * 7308240791216521551275633003567161514313115454857041799836087542470512933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082P03LogY ^ 2) * q11EdgeS003G024082P03LogH3)) = N3.frac (7395932619008709920649812903904719180453233885427680631860979601428371808) (36541203956082607756378165017835807571565577274285208999180437712352564665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36541203956082607756378165017835807571565577274285208999180437712352564665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36541203956082607756378165017835807571565577274285208999180437712352564665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7395932619008709920649812903904719180453233885427680631860979601428371808 : Int) * 36541203956082607756378165017835807571565577274285208999180437712352564665 = (7395932619008709920649812903904719180453233885427680631860979601428371808 : Int) * 36541203956082607756378165017835807571565577274285208999180437712352564665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082P03LogY ^ 2) * q11EdgeS003G024082P03LogH3)) = q11EdgeS003G024082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P03LogY ^ 2) 2 3 q11EdgeS003G024082P03LogH3 q11EdgeS003G024082P03LogH2 q11EdgeS003G024082P03LogH3_exact hBridge32
theorem q11EdgeS003G024082P03LogH1_exact : hsum (q11EdgeS003G024082P03LogY ^ 2) 1 5 = q11EdgeS003G024082P03LogH1 := by
  have hBridge1 : q11EdgeS003G024082P03LogY = N3.frac (-125432796415) (974078831361) := rfl
  have hInt2 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-125432796415 : Int) * (-125432796415 : Int) * (948829569705611477112321 : Int) = (15733386416486836852225 : Int) * 974078831361 * 974078831361 := rfl
  have hBridge6 : (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) = N3.frac (15733386416486836852225) (948829569705611477112321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P03LogY ^ 2) = (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) := pow_two q11EdgeS003G024082P03LogY
  have hBridge8 : (q11EdgeS003G024082P03LogY ^ 2) = N3.frac (15733386416486836852225) (948829569705611477112321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P03LogH1 = N3.frac (2334697601572689280174307712782894953676175993688327678512737811255200761567664418574416905130391) (6934274965234969708958877575484966877096902147484947112575826742806643862170623925459562524147493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P03LogH2 = N3.frac (7395932619008709920649812903904719180453233885427680631860979601428371808) (36541203956082607756378165017835807571565577274285208999180437712352564665) := rfl
  have hInt19 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36541203956082607756378165017835807571565577274285208999180437712352564665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6934274965234969708958877575484966877096902147484947112575826742806643862170623925459562524147493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15733386416486836852225 : Int) * (7395932619008709920649812903904719180453233885427680631860979601428371808 : Int) * (6934274965234969708958877575484966877096902147484947112575826742806643862170623925459562524147493 : Int) = (23272613161032710521348520954572661310541944526678640987462230319652807510789776754562730414560 : Int) * 948829569705611477112321 * 36541203956082607756378165017835807571565577274285208999180437712352564665 := rfl
  have hBridge23 : ((q11EdgeS003G024082P03LogY ^ 2) * q11EdgeS003G024082P03LogH2) = N3.frac (23272613161032710521348520954572661310541944526678640987462230319652807510789776754562730414560) (6934274965234969708958877575484966877096902147484947112575826742806643862170623925459562524147493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6934274965234969708958877575484966877096902147484947112575826742806643862170623925459562524147493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6934274965234969708958877575484966877096902147484947112575826742806643862170623925459562524147493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6934274965234969708958877575484966877096902147484947112575826742806643862170623925459562524147493 + (23272613161032710521348520954572661310541944526678640987462230319652807510789776754562730414560 : Int) * 3) * (6934274965234969708958877575484966877096902147484947112575826742806643862170623925459562524147493 : Int) = (2334697601572689280174307712782894953676175993688327678512737811255200761567664418574416905130391 : Int) * 3 * 6934274965234969708958877575484966877096902147484947112575826742806643862170623925459562524147493 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082P03LogY ^ 2) * q11EdgeS003G024082P03LogH2)) = N3.frac (2334697601572689280174307712782894953676175993688327678512737811255200761567664418574416905130391) (6934274965234969708958877575484966877096902147484947112575826742806643862170623925459562524147493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6934274965234969708958877575484966877096902147484947112575826742806643862170623925459562524147493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6934274965234969708958877575484966877096902147484947112575826742806643862170623925459562524147493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2334697601572689280174307712782894953676175993688327678512737811255200761567664418574416905130391 : Int) * 6934274965234969708958877575484966877096902147484947112575826742806643862170623925459562524147493 = (2334697601572689280174307712782894953676175993688327678512737811255200761567664418574416905130391 : Int) * 6934274965234969708958877575484966877096902147484947112575826742806643862170623925459562524147493 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082P03LogY ^ 2) * q11EdgeS003G024082P03LogH2)) = q11EdgeS003G024082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P03LogY ^ 2) 1 4 q11EdgeS003G024082P03LogH2 q11EdgeS003G024082P03LogH1 q11EdgeS003G024082P03LogH2_exact hBridge32
theorem q11EdgeS003G024082P03LogH0_exact : hsum (q11EdgeS003G024082P03LogY ^ 2) 0 6 = q11EdgeS003G024082P03LogH0 := by
  have hBridge1 : q11EdgeS003G024082P03LogY = N3.frac (-125432796415) (974078831361) := rfl
  have hInt2 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-125432796415 : Int) * (-125432796415 : Int) * (948829569705611477112321 : Int) = (15733386416486836852225 : Int) * 974078831361 * 974078831361 := rfl
  have hBridge6 : (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) = N3.frac (15733386416486836852225) (948829569705611477112321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P03LogY ^ 2) = (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) := pow_two q11EdgeS003G024082P03LogY
  have hBridge8 : (q11EdgeS003G024082P03LogY ^ 2) = N3.frac (15733386416486836852225) (948829569705611477112321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P03LogH0 = N3.frac (6616177831015478440190472751769247349042759654049778146974454142752376503816372804575835549535527500405798385859555031228) (6579445131484290293601942575430056858955226193433786363826842681675072873199373040232868256013344341989621223851931561253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P03LogH1 = N3.frac (2334697601572689280174307712782894953676175993688327678512737811255200761567664418574416905130391) (6934274965234969708958877575484966877096902147484947112575826742806643862170623925459562524147493) := rfl
  have hInt19 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6934274965234969708958877575484966877096902147484947112575826742806643862170623925459562524147493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6579445131484290293601942575430056858955226193433786363826842681675072873199373040232868256013344341989621223851931561253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15733386416486836852225 : Int) * (2334697601572689280174307712782894953676175993688327678512737811255200761567664418574416905130391 : Int) * (6579445131484290293601942575430056858955226193433786363826842681675072873199373040232868256013344341989621223851931561253 : Int) = (36732699531188146588530176339190490087533460615991783147611461077303630616999764342967293522183158416177162007623469975 : Int) * 948829569705611477112321 * 6934274965234969708958877575484966877096902147484947112575826742806643862170623925459562524147493 := rfl
  have hBridge23 : ((q11EdgeS003G024082P03LogY ^ 2) * q11EdgeS003G024082P03LogH1) = N3.frac (36732699531188146588530176339190490087533460615991783147611461077303630616999764342967293522183158416177162007623469975) (6579445131484290293601942575430056858955226193433786363826842681675072873199373040232868256013344341989621223851931561253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6579445131484290293601942575430056858955226193433786363826842681675072873199373040232868256013344341989621223851931561253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6579445131484290293601942575430056858955226193433786363826842681675072873199373040232868256013344341989621223851931561253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6579445131484290293601942575430056858955226193433786363826842681675072873199373040232868256013344341989621223851931561253 + (36732699531188146588530176339190490087533460615991783147611461077303630616999764342967293522183158416177162007623469975 : Int) * 1) * (6579445131484290293601942575430056858955226193433786363826842681675072873199373040232868256013344341989621223851931561253 : Int) = (6616177831015478440190472751769247349042759654049778146974454142752376503816372804575835549535527500405798385859555031228 : Int) * 1 * 6579445131484290293601942575430056858955226193433786363826842681675072873199373040232868256013344341989621223851931561253 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082P03LogY ^ 2) * q11EdgeS003G024082P03LogH1)) = N3.frac (6616177831015478440190472751769247349042759654049778146974454142752376503816372804575835549535527500405798385859555031228) (6579445131484290293601942575430056858955226193433786363826842681675072873199373040232868256013344341989621223851931561253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6579445131484290293601942575430056858955226193433786363826842681675072873199373040232868256013344341989621223851931561253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6579445131484290293601942575430056858955226193433786363826842681675072873199373040232868256013344341989621223851931561253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6616177831015478440190472751769247349042759654049778146974454142752376503816372804575835549535527500405798385859555031228 : Int) * 6579445131484290293601942575430056858955226193433786363826842681675072873199373040232868256013344341989621223851931561253 = (6616177831015478440190472751769247349042759654049778146974454142752376503816372804575835549535527500405798385859555031228 : Int) * 6579445131484290293601942575430056858955226193433786363826842681675072873199373040232868256013344341989621223851931561253 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082P03LogY ^ 2) * q11EdgeS003G024082P03LogH1)) = q11EdgeS003G024082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P03LogY ^ 2) 0 5 q11EdgeS003G024082P03LogH1 q11EdgeS003G024082P03LogH0 q11EdgeS003G024082P03LogH1_exact hBridge32
theorem q11EdgeS003G024082P03LogP0_exact : (q11EdgeS003G024082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G024082P03LogP0 := by
  have hBridge1 : q11EdgeS003G024082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G024082P03LogP1_exact : (q11EdgeS003G024082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G024082P03LogP1 := by
  have hBridge1 : q11EdgeS003G024082P03LogP1 = N3.frac (15733386416486836852225) (948829569705611477112321) := rfl
  have hBridge2 : q11EdgeS003G024082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082P03LogY = N3.frac (-125432796415) (974078831361) := rfl
  have hInt4 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-125432796415 : Int) * (-125432796415 : Int) * (948829569705611477112321 : Int) = (15733386416486836852225 : Int) * 974078831361 * 974078831361 := rfl
  have hBridge8 : (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) = N3.frac (15733386416486836852225) (948829569705611477112321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P03LogY ^ 2) = (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) := pow_two q11EdgeS003G024082P03LogY
  have hBridge10 : (q11EdgeS003G024082P03LogY ^ 2) = N3.frac (15733386416486836852225) (948829569705611477112321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (15733386416486836852225 : Int) * (948829569705611477112321 : Int) = (15733386416486836852225 : Int) * 1 * 948829569705611477112321 := rfl
  have hBridge15 : (q11EdgeS003G024082P03LogP0 * (q11EdgeS003G024082P03LogY ^ 2)) = N3.frac (15733386416486836852225) (948829569705611477112321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15733386416486836852225 : Int) * 948829569705611477112321 = (15733386416486836852225 : Int) * 948829569705611477112321 := rfl
  have hBridge19 : (q11EdgeS003G024082P03LogP0 * (q11EdgeS003G024082P03LogY ^ 2)) = q11EdgeS003G024082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P03LogY ^ 2) 0 q11EdgeS003G024082P03LogP0 q11EdgeS003G024082P03LogP1 q11EdgeS003G024082P03LogP0_exact hBridge19
theorem q11EdgeS003G024082P03LogP2_exact : (q11EdgeS003G024082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G024082P03LogP2 := by
  have hBridge1 : q11EdgeS003G024082P03LogP2 = N3.frac (247539448130492509691447038871884346487450625) (900277552347735828917761354671929502428850007041) := rfl
  have hBridge2 : q11EdgeS003G024082P03LogP1 = N3.frac (15733386416486836852225) (948829569705611477112321) := rfl
  have hBridge3 : q11EdgeS003G024082P03LogY = N3.frac (-125432796415) (974078831361) := rfl
  have hInt4 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-125432796415 : Int) * (-125432796415 : Int) * (948829569705611477112321 : Int) = (15733386416486836852225 : Int) * 974078831361 * 974078831361 := rfl
  have hBridge8 : (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) = N3.frac (15733386416486836852225) (948829569705611477112321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P03LogY ^ 2) = (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) := pow_two q11EdgeS003G024082P03LogY
  have hBridge10 : (q11EdgeS003G024082P03LogY ^ 2) = N3.frac (15733386416486836852225) (948829569705611477112321) := hBridge9.trans hBridge8
  have hInt11 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (900277552347735828917761354671929502428850007041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15733386416486836852225 : Int) * (15733386416486836852225 : Int) * (900277552347735828917761354671929502428850007041 : Int) = (247539448130492509691447038871884346487450625 : Int) * 948829569705611477112321 * 948829569705611477112321 := rfl
  have hBridge15 : (q11EdgeS003G024082P03LogP1 * (q11EdgeS003G024082P03LogY ^ 2)) = N3.frac (247539448130492509691447038871884346487450625) (900277552347735828917761354671929502428850007041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (900277552347735828917761354671929502428850007041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (900277552347735828917761354671929502428850007041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (247539448130492509691447038871884346487450625 : Int) * 900277552347735828917761354671929502428850007041 = (247539448130492509691447038871884346487450625 : Int) * 900277552347735828917761354671929502428850007041 := rfl
  have hBridge19 : (q11EdgeS003G024082P03LogP1 * (q11EdgeS003G024082P03LogY ^ 2)) = q11EdgeS003G024082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P03LogY ^ 2) 1 q11EdgeS003G024082P03LogP1 q11EdgeS003G024082P03LogP2 q11EdgeS003G024082P03LogP1_exact hBridge19
theorem q11EdgeS003G024082P03LogP3_exact : (q11EdgeS003G024082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G024082P03LogP3 := by
  have hBridge1 : q11EdgeS003G024082P03LogP3 = N3.frac (3894633790760938773098523827227453523758378368143911697740108890625) (854209962609723298201048013403953943231403105113160729850971271197852161) := rfl
  have hBridge2 : q11EdgeS003G024082P03LogP2 = N3.frac (247539448130492509691447038871884346487450625) (900277552347735828917761354671929502428850007041) := rfl
  have hBridge3 : q11EdgeS003G024082P03LogY = N3.frac (-125432796415) (974078831361) := rfl
  have hInt4 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-125432796415 : Int) * (-125432796415 : Int) * (948829569705611477112321 : Int) = (15733386416486836852225 : Int) * 974078831361 * 974078831361 := rfl
  have hBridge8 : (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) = N3.frac (15733386416486836852225) (948829569705611477112321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P03LogY ^ 2) = (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) := pow_two q11EdgeS003G024082P03LogY
  have hBridge10 : (q11EdgeS003G024082P03LogY ^ 2) = N3.frac (15733386416486836852225) (948829569705611477112321) := hBridge9.trans hBridge8
  have hInt11 : (900277552347735828917761354671929502428850007041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (854209962609723298201048013403953943231403105113160729850971271197852161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (247539448130492509691447038871884346487450625 : Int) * (15733386416486836852225 : Int) * (854209962609723298201048013403953943231403105113160729850971271197852161 : Int) = (3894633790760938773098523827227453523758378368143911697740108890625 : Int) * 900277552347735828917761354671929502428850007041 * 948829569705611477112321 := rfl
  have hBridge15 : (q11EdgeS003G024082P03LogP2 * (q11EdgeS003G024082P03LogY ^ 2)) = N3.frac (3894633790760938773098523827227453523758378368143911697740108890625) (854209962609723298201048013403953943231403105113160729850971271197852161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (854209962609723298201048013403953943231403105113160729850971271197852161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (854209962609723298201048013403953943231403105113160729850971271197852161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3894633790760938773098523827227453523758378368143911697740108890625 : Int) * 854209962609723298201048013403953943231403105113160729850971271197852161 = (3894633790760938773098523827227453523758378368143911697740108890625 : Int) * 854209962609723298201048013403953943231403105113160729850971271197852161 := rfl
  have hBridge19 : (q11EdgeS003G024082P03LogP2 * (q11EdgeS003G024082P03LogY ^ 2)) = q11EdgeS003G024082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P03LogY ^ 2) 2 q11EdgeS003G024082P03LogP2 q11EdgeS003G024082P03LogP3 q11EdgeS003G024082P03LogP2_exact hBridge19
theorem q11EdgeS003G024082P03LogP4_exact : (q11EdgeS003G024082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G024082P03LogP4 := by
  have hBridge1 : q11EdgeS003G024082P03LogP4 = N3.frac (61275778380748791651339195732733987062812976706152680614545441304846355008440611812890625) (810499671261230225722466210121619505115222328926812000171200528379997334539423575703065749575681) := rfl
  have hBridge2 : q11EdgeS003G024082P03LogP3 = N3.frac (3894633790760938773098523827227453523758378368143911697740108890625) (854209962609723298201048013403953943231403105113160729850971271197852161) := rfl
  have hBridge3 : q11EdgeS003G024082P03LogY = N3.frac (-125432796415) (974078831361) := rfl
  have hInt4 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-125432796415 : Int) * (-125432796415 : Int) * (948829569705611477112321 : Int) = (15733386416486836852225 : Int) * 974078831361 * 974078831361 := rfl
  have hBridge8 : (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) = N3.frac (15733386416486836852225) (948829569705611477112321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P03LogY ^ 2) = (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) := pow_two q11EdgeS003G024082P03LogY
  have hBridge10 : (q11EdgeS003G024082P03LogY ^ 2) = N3.frac (15733386416486836852225) (948829569705611477112321) := hBridge9.trans hBridge8
  have hInt11 : (854209962609723298201048013403953943231403105113160729850971271197852161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (810499671261230225722466210121619505115222328926812000171200528379997334539423575703065749575681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3894633790760938773098523827227453523758378368143911697740108890625 : Int) * (15733386416486836852225 : Int) * (810499671261230225722466210121619505115222328926812000171200528379997334539423575703065749575681 : Int) = (61275778380748791651339195732733987062812976706152680614545441304846355008440611812890625 : Int) * 854209962609723298201048013403953943231403105113160729850971271197852161 * 948829569705611477112321 := rfl
  have hBridge15 : (q11EdgeS003G024082P03LogP3 * (q11EdgeS003G024082P03LogY ^ 2)) = N3.frac (61275778380748791651339195732733987062812976706152680614545441304846355008440611812890625) (810499671261230225722466210121619505115222328926812000171200528379997334539423575703065749575681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (810499671261230225722466210121619505115222328926812000171200528379997334539423575703065749575681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (810499671261230225722466210121619505115222328926812000171200528379997334539423575703065749575681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61275778380748791651339195732733987062812976706152680614545441304846355008440611812890625 : Int) * 810499671261230225722466210121619505115222328926812000171200528379997334539423575703065749575681 = (61275778380748791651339195732733987062812976706152680614545441304846355008440611812890625 : Int) * 810499671261230225722466210121619505115222328926812000171200528379997334539423575703065749575681 := rfl
  have hBridge19 : (q11EdgeS003G024082P03LogP3 * (q11EdgeS003G024082P03LogY ^ 2)) = q11EdgeS003G024082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P03LogY ^ 2) 3 q11EdgeS003G024082P03LogP3 q11EdgeS003G024082P03LogP4 q11EdgeS003G024082P03LogP3_exact hBridge19
theorem q11EdgeS003G024082P03LogP5_exact : (q11EdgeS003G024082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G024082P03LogP5 := by
  have hBridge1 : q11EdgeS003G024082P03LogP5 = N3.frac (964075499235330821540114759615772412351868793112040751736381398061026038050987983349236583829590822553212890625) (769026054329332631719707573751565087410351113518234769797942651104878647516809835871374211741819468544241441748927065601) := rfl
  have hBridge2 : q11EdgeS003G024082P03LogP4 = N3.frac (61275778380748791651339195732733987062812976706152680614545441304846355008440611812890625) (810499671261230225722466210121619505115222328926812000171200528379997334539423575703065749575681) := rfl
  have hBridge3 : q11EdgeS003G024082P03LogY = N3.frac (-125432796415) (974078831361) := rfl
  have hInt4 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-125432796415 : Int) * (-125432796415 : Int) * (948829569705611477112321 : Int) = (15733386416486836852225 : Int) * 974078831361 * 974078831361 := rfl
  have hBridge8 : (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) = N3.frac (15733386416486836852225) (948829569705611477112321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P03LogY ^ 2) = (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) := pow_two q11EdgeS003G024082P03LogY
  have hBridge10 : (q11EdgeS003G024082P03LogY ^ 2) = N3.frac (15733386416486836852225) (948829569705611477112321) := hBridge9.trans hBridge8
  have hInt11 : (810499671261230225722466210121619505115222328926812000171200528379997334539423575703065749575681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (769026054329332631719707573751565087410351113518234769797942651104878647516809835871374211741819468544241441748927065601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61275778380748791651339195732733987062812976706152680614545441304846355008440611812890625 : Int) * (15733386416486836852225 : Int) * (769026054329332631719707573751565087410351113518234769797942651104878647516809835871374211741819468544241441748927065601 : Int) = (964075499235330821540114759615772412351868793112040751736381398061026038050987983349236583829590822553212890625 : Int) * 810499671261230225722466210121619505115222328926812000171200528379997334539423575703065749575681 * 948829569705611477112321 := rfl
  have hBridge15 : (q11EdgeS003G024082P03LogP4 * (q11EdgeS003G024082P03LogY ^ 2)) = N3.frac (964075499235330821540114759615772412351868793112040751736381398061026038050987983349236583829590822553212890625) (769026054329332631719707573751565087410351113518234769797942651104878647516809835871374211741819468544241441748927065601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (769026054329332631719707573751565087410351113518234769797942651104878647516809835871374211741819468544241441748927065601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (769026054329332631719707573751565087410351113518234769797942651104878647516809835871374211741819468544241441748927065601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (964075499235330821540114759615772412351868793112040751736381398061026038050987983349236583829590822553212890625 : Int) * 769026054329332631719707573751565087410351113518234769797942651104878647516809835871374211741819468544241441748927065601 = (964075499235330821540114759615772412351868793112040751736381398061026038050987983349236583829590822553212890625 : Int) * 769026054329332631719707573751565087410351113518234769797942651104878647516809835871374211741819468544241441748927065601 := rfl
  have hBridge19 : (q11EdgeS003G024082P03LogP4 * (q11EdgeS003G024082P03LogY ^ 2)) = q11EdgeS003G024082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P03LogY ^ 2) 4 q11EdgeS003G024082P03LogP4 q11EdgeS003G024082P03LogP5 q11EdgeS003G024082P03LogP4_exact hBridge19
theorem q11EdgeS003G024082P03LogP6_exact : (q11EdgeS003G024082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G024082P03LogP6 := by
  have hBridge1 : q11EdgeS003G024082P03LogP6 = N3.frac (15168172364136919816240335609685011747981048273454674841742487182569698428937788087424619115859772557725396462377023451232168212890625) (729674660221704875145426284149098096613328319958778266749410492505922334106561417719646377949768842756406265310483221950059188871678739612369921) := rfl
  have hBridge2 : q11EdgeS003G024082P03LogP5 = N3.frac (964075499235330821540114759615772412351868793112040751736381398061026038050987983349236583829590822553212890625) (769026054329332631719707573751565087410351113518234769797942651104878647516809835871374211741819468544241441748927065601) := rfl
  have hBridge3 : q11EdgeS003G024082P03LogY = N3.frac (-125432796415) (974078831361) := rfl
  have hInt4 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-125432796415 : Int) * (-125432796415 : Int) * (948829569705611477112321 : Int) = (15733386416486836852225 : Int) * 974078831361 * 974078831361 := rfl
  have hBridge8 : (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) = N3.frac (15733386416486836852225) (948829569705611477112321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P03LogY ^ 2) = (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) := pow_two q11EdgeS003G024082P03LogY
  have hBridge10 : (q11EdgeS003G024082P03LogY ^ 2) = N3.frac (15733386416486836852225) (948829569705611477112321) := hBridge9.trans hBridge8
  have hInt11 : (769026054329332631719707573751565087410351113518234769797942651104878647516809835871374211741819468544241441748927065601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (729674660221704875145426284149098096613328319958778266749410492505922334106561417719646377949768842756406265310483221950059188871678739612369921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (964075499235330821540114759615772412351868793112040751736381398061026038050987983349236583829590822553212890625 : Int) * (15733386416486836852225 : Int) * (729674660221704875145426284149098096613328319958778266749410492505922334106561417719646377949768842756406265310483221950059188871678739612369921 : Int) = (15168172364136919816240335609685011747981048273454674841742487182569698428937788087424619115859772557725396462377023451232168212890625 : Int) * 769026054329332631719707573751565087410351113518234769797942651104878647516809835871374211741819468544241441748927065601 * 948829569705611477112321 := rfl
  have hBridge15 : (q11EdgeS003G024082P03LogP5 * (q11EdgeS003G024082P03LogY ^ 2)) = N3.frac (15168172364136919816240335609685011747981048273454674841742487182569698428937788087424619115859772557725396462377023451232168212890625) (729674660221704875145426284149098096613328319958778266749410492505922334106561417719646377949768842756406265310483221950059188871678739612369921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (729674660221704875145426284149098096613328319958778266749410492505922334106561417719646377949768842756406265310483221950059188871678739612369921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (729674660221704875145426284149098096613328319958778266749410492505922334106561417719646377949768842756406265310483221950059188871678739612369921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15168172364136919816240335609685011747981048273454674841742487182569698428937788087424619115859772557725396462377023451232168212890625 : Int) * 729674660221704875145426284149098096613328319958778266749410492505922334106561417719646377949768842756406265310483221950059188871678739612369921 = (15168172364136919816240335609685011747981048273454674841742487182569698428937788087424619115859772557725396462377023451232168212890625 : Int) * 729674660221704875145426284149098096613328319958778266749410492505922334106561417719646377949768842756406265310483221950059188871678739612369921 := rfl
  have hBridge19 : (q11EdgeS003G024082P03LogP5 * (q11EdgeS003G024082P03LogY ^ 2)) = q11EdgeS003G024082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P03LogY ^ 2) 5 q11EdgeS003G024082P03LogP5 q11EdgeS003G024082P03LogP6 q11EdgeS003G024082P03LogP5_exact hBridge19
def q11EdgeS003G024082P03LogPositive : QI := ⟨((1239496121167 : Rat) / 1099511627776), ((1239496121181 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G024082P03LogPositive_exact : logPos q11EdgeS003G024082P03LogArgument q11EdgeS003G024082P03LogK = q11EdgeS003G024082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G024082P03LogArgument q11EdgeS003G024082P03LogK q11EdgeS003G024082P03LogDown q11EdgeS003G024082P03LogUp q11EdgeS003G024082P03LogY q11EdgeS003G024082P03LogH0 q11EdgeS003G024082P03LogP6 q11EdgeS003G024082P03LogPositive
    q11EdgeS003G024082P03LogDown_exact q11EdgeS003G024082P03LogUp_exact q11EdgeS003G024082P03LogY_exact q11EdgeS003G024082P03LogH0_exact q11EdgeS003G024082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P03LogDown = N3.frac (424323017473) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G024082P03LogUp = N3.frac (848646034947) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G024082P03LogY = N3.frac (-125432796415) (974078831361) := rfl
  have hBridge7 : q11EdgeS003G024082P03LogH0 = N3.frac (6616177831015478440190472751769247349042759654049778146974454142752376503816372804575835549535527500405798385859555031228) (6579445131484290293601942575430056858955226193433786363826842681675072873199373040232868256013344341989621223851931561253) := rfl
  have hBridge8 : q11EdgeS003G024082P03LogP6 = N3.frac (15168172364136919816240335609685011747981048273454674841742487182569698428937788087424619115859772557725396462377023451232168212890625) (729674660221704875145426284149098096613328319958778266749410492505922334106561417719646377949768842756406265310483221950059188871678739612369921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (424323017473 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 424323017472 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G024082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (974078831361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 974078831360 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-125432796415 : Int) * 1 < (0 : Int) * 974078831361 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125432796414 rfl
  have hBridge16 : q11EdgeS003G024082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G024082P03LogY) = N3.frac (125432796415) (974078831361) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-125432796415) (974078831361))
  have hInt18 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6579445131484290293601942575430056858955226193433786363826842681675072873199373040232868256013344341989621223851931561253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6408898224680038476522255799194340377164889137923399153009788483128450314250557828187921946118552617466531763320732074087874428855333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-125432796415 : Int) * (6616177831015478440190472751769247349042759654049778146974454142752376503816372804575835549535527500405798385859555031228 : Int) * (6408898224680038476522255799194340377164889137923399153009788483128450314250557828187921946118552617466531763320732074087874428855333 : Int) = (-829885686923200779902233322495276833790258916816201652585362654693612189760628560540103360913409468768034338819057181014510691447620 : Int) * 974078831361 * 6579445131484290293601942575430056858955226193433786363826842681675072873199373040232868256013344341989621223851931561253 := rfl
  have hBridge22 : (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogH0) = N3.frac (-829885686923200779902233322495276833790258916816201652585362654693612189760628560540103360913409468768034338819057181014510691447620) (6408898224680038476522255799194340377164889137923399153009788483128450314250557828187921946118552617466531763320732074087874428855333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6408898224680038476522255799194340377164889137923399153009788483128450314250557828187921946118552617466531763320732074087874428855333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6408898224680038476522255799194340377164889137923399153009788483128450314250557828187921946118552617466531763320732074087874428855333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-829885686923200779902233322495276833790258916816201652585362654693612189760628560540103360913409468768034338819057181014510691447620 : Int) * (6408898224680038476522255799194340377164889137923399153009788483128450314250557828187921946118552617466531763320732074087874428855333 : Int) = (-1659771373846401559804466644990553667580517833632403305170725309387224379521257121080206721826818937536068677638114362029021382895240 : Int) * 1 * 6408898224680038476522255799194340377164889137923399153009788483128450314250557828187921946118552617466531763320732074087874428855333 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogH0)) = N3.frac (-1659771373846401559804466644990553667580517833632403305170725309387224379521257121080206721826818937536068677638114362029021382895240) (6408898224680038476522255799194340377164889137923399153009788483128450314250557828187921946118552617466531763320732074087874428855333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (729674660221704875145426284149098096613328319958778266749410492505922334106561417719646377949768842756406265310483221950059188871678739612369921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (710760640302493037948693249788126192231260321802052225768590896775840275577948737814524501363487353512249584909774010659311638200904402871846710787307892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (125432796415 : Int) * (15168172364136919816240335609685011747981048273454674841742487182569698428937788087424619115859772557725396462377023451232168212890625 : Int) * (710760640302493037948693249788126192231260321802052225768590896775840275577948737814524501363487353512249584909774010659311638200904402871846710787307892481 : Int) = (1902586276138415510495653227240894980861390115362527478154307738627011919584898917870344471218556148921373489940498389532085236346544144287109375 : Int) * 974078831361 * 729674660221704875145426284149098096613328319958778266749410492505922334106561417719646377949768842756406265310483221950059188871678739612369921 := rfl
  have hBridge32 : ((-q11EdgeS003G024082P03LogY) * q11EdgeS003G024082P03LogP6) = N3.frac (1902586276138415510495653227240894980861390115362527478154307738627011919584898917870344471218556148921373489940498389532085236346544144287109375) (710760640302493037948693249788126192231260321802052225768590896775840275577948737814524501363487353512249584909774010659311638200904402871846710787307892481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (974078831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-125432796415 : Int) * (-125432796415 : Int) * (948829569705611477112321 : Int) = (15733386416486836852225 : Int) * 974078831361 * 974078831361 := rfl
  have hBridge37 : (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) = N3.frac (15733386416486836852225) (948829569705611477112321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G024082P03LogY ^ 2) = (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogY) := pow_two q11EdgeS003G024082P03LogY
  have hBridge39 : (q11EdgeS003G024082P03LogY ^ 2) = N3.frac (15733386416486836852225) (948829569705611477112321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 948829569705611477112321 - (15733386416486836852225 : Int) * 1) * (948829569705611477112321 : Int) = (933096183289124640260096 : Int) * 1 * 948829569705611477112321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G024082P03LogY ^ 2)) = N3.frac (933096183289124640260096) (948829569705611477112321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (710760640302493037948693249788126192231260321802052225768590896775840275577948737814524501363487353512249584909774010659311638200904402871846710787307892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (948829569705611477112321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (698974886400474236775222393483297478673943157263934859622852318874920934055170819240084276687147128320572003785960889029543399013791674062274324394468704256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (933096183289124640260096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1902586276138415510495653227240894980861390115362527478154307738627011919584898917870344471218556148921373489940498389532085236346544144287109375 : Int) * 948829569705611477112321 * (698974886400474236775222393483297478673943157263934859622852318874920934055170819240084276687147128320572003785960889029543399013791674062274324394468704256 : Int) = (1902586276138415510495653227240894980861390115362527478154307738627011919584898917870344471218556148921373489940498389532085236346544144287109375 : Int) * 710760640302493037948693249788126192231260321802052225768590896775840275577948737814524501363487353512249584909774010659311638200904402871846710787307892481 * (933096183289124640260096 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G024082P03LogY) * q11EdgeS003G024082P03LogP6) / ((1 : Rat) - (q11EdgeS003G024082P03LogY ^ 2))) = N3.frac (1902586276138415510495653227240894980861390115362527478154307738627011919584898917870344471218556148921373489940498389532085236346544144287109375) (698974886400474236775222393483297478673943157263934859622852318874920934055170819240084276687147128320572003785960889029543399013791674062274324394468704256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (698974886400474236775222393483297478673943157263934859622852318874920934055170819240084276687147128320572003785960889029543399013791674062274324394468704256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (349487443200237118387611196741648739336971578631967429811426159437460467027585409620042138343573564160286001892980444514771699506895837031137162197234352128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1902586276138415510495653227240894980861390115362527478154307738627011919584898917870344471218556148921373489940498389532085236346544144287109375 : Int) * (349487443200237118387611196741648739336971578631967429811426159437460467027585409620042138343573564160286001892980444514771699506895837031137162197234352128 : Int) = (1902586276138415510495653227240894980861390115362527478154307738627011919584898917870344471218556148921373489940498389532085236346544144287109375 : Int) * 1 * 698974886400474236775222393483297478673943157263934859622852318874920934055170819240084276687147128320572003785960889029543399013791674062274324394468704256 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G024082P03LogY) * q11EdgeS003G024082P03LogP6) / ((1 : Rat) - (q11EdgeS003G024082P03LogY ^ 2)))) = N3.frac (1902586276138415510495653227240894980861390115362527478154307738627011919584898917870344471218556148921373489940498389532085236346544144287109375) (349487443200237118387611196741648739336971578631967429811426159437460467027585409620042138343573564160286001892980444514771699506895837031137162197234352128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G024082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G024082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G024082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G024082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((848646034947 : Int) * 549755813888 - (424323017473 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G024082P03LogUp - q11EdgeS003G024082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (848646034946 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (424323017473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (848646034946 : Int) = (1 : Int) * 1099511627776 * (424323017473 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G024082P03LogUp - q11EdgeS003G024082P03LogDown) / q11EdgeS003G024082P03LogDown) = N3.frac (1) (848646034946) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6408898224680038476522255799194340377164889137923399153009788483128450314250557828187921946118552617466531763320732074087874428855333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (349487443200237118387611196741648739336971578631967429811426159437460467027585409620042138343573564160286001892980444514771699506895837031137162197234352128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (26910533126418258115846062149106952928946811554661492095479814276684455961124076540743244652455164440342022145759494227637420862030979451397561489187045113856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1659771373846401559804466644990553667580517833632403305170725309387224379521257121080206721826818937536068677638114362029021382895240 : Int) * 349487443200237118387611196741648739336971578631967429811426159437460467027585409620042138343573564160286001892980444514771699506895837031137162197234352128 - (1902586276138415510495653227240894980861390115362527478154307738627011919584898917870344471218556148921373489940498389532085236346544144287109375 : Int) * 6408898224680038476522255799194340377164889137923399153009788483128450314250557828187921946118552617466531763320732074087874428855333) * (26910533126418258115846062149106952928946811554661492095479814276684455961124076540743244652455164440342022145759494227637420862030979451397561489187045113856 : Int) = (-6969268503455307706285288958736286412246811924951657223889229278500464301152704436788919570750684766517488577464414496262335648123605876055673356546148965555 : Int) * 6408898224680038476522255799194340377164889137923399153009788483128450314250557828187921946118552617466531763320732074087874428855333 * 349487443200237118387611196741648739336971578631967429811426159437460467027585409620042138343573564160286001892980444514771699506895837031137162197234352128 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082P03LogY) * q11EdgeS003G024082P03LogP6) / ((1 : Rat) - (q11EdgeS003G024082P03LogY ^ 2))))) = N3.frac (-6969268503455307706285288958736286412246811924951657223889229278500464301152704436788919570750684766517488577464414496262335648123605876055673356546148965555) (26910533126418258115846062149106952928946811554661492095479814276684455961124076540743244652455164440342022145759494227637420862030979451397561489187045113856) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G024082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (26910533126418258115846062149106952928946811554661492095479814276684455961124076540743244652455164440342022145759494227637420862030979451397561489187045113856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (12831942141732338960574179720452763046716123368578668639888674867956378918230093260165808035113889904185305664901492227381430083289613462160855049699328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6969268503455307706285288958736286412246811924951657223889229278500464301152704436788919570750684766517488577464414496262335648123605876055673356546148965555 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 26910533126418258115846062149106952928946811554661492095479814276684455961124076540743244652455164440342022145759494227637420862030979451397561489187045113856) * (12831942141732338960574179720452763046716123368578668639888674867956378918230093260165808035113889904185305664901492227381430083289613462160855049699328000000000000000000000 : Int) = (14465642845358058985154024821305919109145661911634805012264279721885378418871653373672300826319601115295547750821556436249499109924316977333181174074080287520111658235584177 : Int) * 26910533126418258115846062149106952928946811554661492095479814276684455961124076540743244652455164440342022145759494227637420862030979451397561489187045113856 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082P03LogY) * q11EdgeS003G024082P03LogP6) / ((1 : Rat) - (q11EdgeS003G024082P03LogY ^ 2))))) + ((q11EdgeS003G024082P03LogK : Rat) * L2.lo)) = N3.frac (14465642845358058985154024821305919109145661911634805012264279721885378418871653373672300826319601115295547750821556436249499109924316977333181174074080287520111658235584177) (12831942141732338960574179720452763046716123368578668639888674867956378918230093260165808035113889904185305664901492227381430083289613462160855049699328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6408898224680038476522255799194340377164889137923399153009788483128450314250557828187921946118552617466531763320732074087874428855333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (349487443200237118387611196741648739336971578631967429811426159437460467027585409620042138343573564160286001892980444514771699506895837031137162197234352128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (26910533126418258115846062149106952928946811554661492095479814276684455961124076540743244652455164440342022145759494227637420862030979451397561489187045113856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1659771373846401559804466644990553667580517833632403305170725309387224379521257121080206721826818937536068677638114362029021382895240 : Int) * 349487443200237118387611196741648739336971578631967429811426159437460467027585409620042138343573564160286001892980444514771699506895837031137162197234352128 + (1902586276138415510495653227240894980861390115362527478154307738627011919584898917870344471218556148921373489940498389532085236346544144287109375 : Int) * 6408898224680038476522255799194340377164889137923399153009788483128450314250557828187921946118552617466531763320732074087874428855333) * (26910533126418258115846062149106952928946811554661492095479814276684455961124076540743244652455164440342022145759494227637420862030979451397561489187045113856 : Int) = (-6969268503162309419759972970119955815251714097899003146123400046864700909404144601172845137398651717949830930530522978811498896135664749658305558325934121805 : Int) * 6408898224680038476522255799194340377164889137923399153009788483128450314250557828187921946118552617466531763320732074087874428855333 * 349487443200237118387611196741648739336971578631967429811426159437460467027585409620042138343573564160286001892980444514771699506895837031137162197234352128 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082P03LogY) * q11EdgeS003G024082P03LogP6) / ((1 : Rat) - (q11EdgeS003G024082P03LogY ^ 2))))) = N3.frac (-6969268503162309419759972970119955815251714097899003146123400046864700909404144601172845137398651717949830930530522978811498896135664749658305558325934121805) (26910533126418258115846062149106952928946811554661492095479814276684455961124076540743244652455164440342022145759494227637420862030979451397561489187045113856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (26910533126418258115846062149106952928946811554661492095479814276684455961124076540743244652455164440342022145759494227637420862030979451397561489187045113856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (848646034946 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (26910533126418258115846062149106952928946811554661492095479814276684455961124076540743244652455164440342022145759494227637420862030979451397561489187045113856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6969268503162309419759972970119955815251714097899003146123400046864700909404144601172845137398651717949830930530522978811498896135664749658305558325934121805 : Int) * 848646034946 + (1 : Int) * 26910533126418258115846062149106952928946811554661492095479814276684455961124076540743244652455164440342022145759494227637420862030979451397561489187045113856) * (26910533126418258115846062149106952928946811554661492095479814276684455961124076540743244652455164440342022145759494227637420862030979451397561489187045113856 : Int) = (-6969268503130599458223263974550526980402027785500418885461432725976639434392787509742214274346310571670532534539756185764193960512897258161499797615315739469 : Int) * 26910533126418258115846062149106952928946811554661492095479814276684455961124076540743244652455164440342022145759494227637420862030979451397561489187045113856 * 848646034946 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082P03LogY) * q11EdgeS003G024082P03LogP6) / ((1 : Rat) - (q11EdgeS003G024082P03LogY ^ 2))))) + ((q11EdgeS003G024082P03LogUp - q11EdgeS003G024082P03LogDown) / q11EdgeS003G024082P03LogDown)) = N3.frac (-6969268503130599458223263974550526980402027785500418885461432725976639434392787509742214274346310571670532534539756185764193960512897258161499797615315739469) (26910533126418258115846062149106952928946811554661492095479814276684455961124076540743244652455164440342022145759494227637420862030979451397561489187045113856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G024082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (26910533126418258115846062149106952928946811554661492095479814276684455961124076540743244652455164440342022145759494227637420862030979451397561489187045113856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (12831942141732338960574179720452763046716123368578668639888674867956378918230093260165808035113889904185305664901492227381430083289613462160855049699328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6969268503130599458223263974550526980402027785500418885461432725976639434392787509742214274346310571670532534539756185764193960512897258161499797615315739469 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 26910533126418258115846062149106952928946811554661492095479814276684455961124076540743244652455164440342022145759494227637420862030979451397561489187045113856) * (12831942141732338960574179720452763046716123368578668639888674867956378918230093260165808035113889904185305664901492227381430083289613462160855049699328000000000000000000000 : Int) = (14465642845512891943430700069661115083532104221848586485560297452423340307638360105277865996763432724987378639679192239175956387175669099806634886849737552701078570971701583 : Int) * 26910533126418258115846062149106952928946811554661492095479814276684455961124076540743244652455164440342022145759494227637420862030979451397561489187045113856 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082P03LogY) * q11EdgeS003G024082P03LogP6) / ((1 : Rat) - (q11EdgeS003G024082P03LogY ^ 2))))) + ((q11EdgeS003G024082P03LogUp - q11EdgeS003G024082P03LogDown) / q11EdgeS003G024082P03LogDown)) + ((q11EdgeS003G024082P03LogK : Rat) * L2.hi)) = N3.frac (14465642845512891943430700069661115083532104221848586485560297452423340307638360105277865996763432724987378639679192239175956387175669099806634886849737552701078570971701583) (12831942141732338960574179720452763046716123368578668639888674867956378918230093260165808035113889904185305664901492227381430083289613462160855049699328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (12831942141732338960574179720452763046716123368578668639888674867956378918230093260165808035113889904185305664901492227381430083289613462160855049699328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1239496121167 : Int) * 12831942141732338960574179720452763046716123368578668639888674867956378918230093260165808035113889904185305664901492227381430083289613462160855049699328000000000000000000000 ≤ (14465642845358058985154024821305919109145661911634805012264279721885378418871653373672300826319601115295547750821556436249499109924316977333181174074080287520111658235584177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9286980768356146678026472308142404838242667252065806986853427726220697322685013547826214170865107987673649541054561174667286065472567876068760934876291683881754539539300352 rfl
  have hInt115 : (14465642845358058985154024821305919109145661911634805012264279721885378418871653373672300826319601115295547750821556436249499109924316977333181174074080287520111658235584177 : Int) * 1099511627776 < ((1239496121167 : Int)+1) * 12831942141732338960574179720452763046716123368578668639888674867956378918230093260165808035113889904185305664901492227381430083289613462160855049699328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3544961373376192282547707412310358208473456116512861653035247141735681595545079712339593864248781916511656123846931052714144017817045586092094114823036316118245460460699647 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082P03LogY) * q11EdgeS003G024082P03LogP6) / ((1 : Rat) - (q11EdgeS003G024082P03LogY ^ 2))))) + ((q11EdgeS003G024082P03LogK : Rat) * L2.lo))) = N3.frac (1239496121167) 1099511627776 := root129_rdn_cert (1239496121167 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12831942141732338960574179720452763046716123368578668639888674867956378918230093260165808035113889904185305664901492227381430083289613462160855049699328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1239496121181 : Int)-1) * 12831942141732338960574179720452763046716123368578668639888674867956378918230093260165808035113889904185305664901492227381430083289613462160855049699328000000000000000000000 < (14465642845512891943430700069661115083532104221848586485560297452423340307638360105277865996763432724987378639679192239175956387175669099806634886849737552701078570971701583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12712370913996434282912728367376072599605881712599045470652474922120938968145507700818887265091817570840758699980947546263802260447195950531332036190445119967549556845969407 rfl
  have hInt119 : (14465642845512891943430700069661115083532104221848586485560297452423340307638360105277865996763432724987378639679192239175956387175669099806634886849737552701078570971701583 : Int) * 1099511627776 ≤ (1239496121181 : Int) * 12831942141732338960574179720452763046716123368578668639888674867956378918230093260165808035113889904185305664901492227381430083289613462160855049699328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119571227735904677661451353076690447110241655979623169236199945835439950084585559346920770022072333344546964920544681117627822842417511629523013508882880032450443154030592 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082P03LogY) * q11EdgeS003G024082P03LogP6) / ((1 : Rat) - (q11EdgeS003G024082P03LogY ^ 2))))) + ((q11EdgeS003G024082P03LogUp - q11EdgeS003G024082P03LogDown) / q11EdgeS003G024082P03LogDown)) + ((q11EdgeS003G024082P03LogK : Rat) * L2.hi))) = N3.frac (1239496121181) 1099511627776 := root129_rup_cert (1239496121181 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G024082P03LogPositive.lo = N3.frac (1239496121167) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G024082P03LogPositive.hi = N3.frac (1239496121181) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1239496121167 : Int) * 1099511627776 = (1239496121167 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082P03LogY) * q11EdgeS003G024082P03LogP6) / ((1 : Rat) - (q11EdgeS003G024082P03LogY ^ 2))))) + ((q11EdgeS003G024082P03LogK : Rat) * L2.lo))) = q11EdgeS003G024082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1239496121181 : Int) * 1099511627776 = (1239496121181 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G024082P03LogY * q11EdgeS003G024082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082P03LogY) * q11EdgeS003G024082P03LogP6) / ((1 : Rat) - (q11EdgeS003G024082P03LogY ^ 2))))) + ((q11EdgeS003G024082P03LogUp - q11EdgeS003G024082P03LogDown) / q11EdgeS003G024082P03LogDown)) + ((q11EdgeS003G024082P03LogK : Rat) * L2.hi))) = q11EdgeS003G024082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G024082P03LogValue : QI := ⟨((1239496121167 : Rat) / 1099511627776), ((1239496121181 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G024082P03LogValue_exact : logI q11EdgeS003G024082P03LogArgument = q11EdgeS003G024082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G024082P03LogArgument q11EdgeS003G024082P03LogK q11EdgeS003G024082P03LogPositive q11EdgeS003G024082P03LogValue q11EdgeS003G024082P03LogK_exact q11EdgeS003G024082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P03LogArgument = N3.frac (5047897498602004897101247867394468616118561) (1635022661680992907116554756724568126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1635022661680992907116554756724568126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1635022661680992907116554756724568126562499 rfl
  have hInt7 : (0 : Int) * 1635022661680992907116554756724568126562500 < (5047897498602004897101247867394468616118561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5047897498602004897101247867394468616118560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G024082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082P03LogPositive.lo = N3.frac (1239496121167) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G024082P03LogPositive.hi = N3.frac (1239496121181) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G024082P03LogValue.lo = N3.frac (1239496121167) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G024082P03LogValue.hi = N3.frac (1239496121181) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1239496121167 : Int) * 1099511627776 = (1239496121167 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G024082P03LogPositive.lo = q11EdgeS003G024082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1239496121181 : Int) * 1099511627776 = (1239496121181 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G024082P03LogPositive.hi = q11EdgeS003G024082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G024082P03AtanMagnitude : Rat := ((2204517227842938023919 : Rat) / 433591156212500000000)
def q11EdgeS003G024082P03AtanReduced : Rat := ((433591156212500000000 : Rat) / 2204517227842938023919)
def q11EdgeS003G024082P03AtanRatio : Rat := ((-470152602992938023919 : Rat) / 9251660067584252095676)
def q11EdgeS003G024082P03AtanDown : Rat := ((-27937594445 : Rat) / 549755813888)
def q11EdgeS003G024082P03AtanUp : Rat := ((-55875188889 : Rat) / 1099511627776)
def q11EdgeS003G024082P03AtanIndex : Nat := 1
theorem q11EdgeS003G024082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G024082P03AtanArgument = q11EdgeS003G024082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G024082P03AtanArgument = N3.frac (2204517227842938023919) (433591156212500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (433591156212500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 433591156212499999999 rfl
  have hInt5 : (0 : Int) * 433591156212500000000 ≤ (2204517227842938023919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2204517227842938023919 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G024082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G024082P03AtanMagnitude = N3.frac (2204517227842938023919) (433591156212500000000) := rfl
  have hInt8 : (433591156212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (433591156212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2204517227842938023919 : Int) * 433591156212500000000 = (2204517227842938023919 : Int) * 433591156212500000000 := rfl
  have hBridge11 : q11EdgeS003G024082P03AtanArgument = q11EdgeS003G024082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G024082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G024082P03AtanMagnitude = q11EdgeS003G024082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G024082P03AtanMagnitude = N3.frac (2204517227842938023919) (433591156212500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (433591156212500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 433591156212499999999 rfl
  have hInt5 : (1 : Int) * 433591156212500000000 < (2204517227842938023919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1770926071630438023918 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G024082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (433591156212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2204517227842938023919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2204517227842938023919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 433591156212500000000 * (2204517227842938023919 : Int) = (433591156212500000000 : Int) * 1 * (2204517227842938023919 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G024082P03AtanMagnitude) = N3.frac (433591156212500000000) (2204517227842938023919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G024082P03AtanReduced = N3.frac (433591156212500000000) (2204517227842938023919) := rfl
  have hInt14 : (2204517227842938023919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2204517227842938023919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (433591156212500000000 : Int) * 2204517227842938023919 = (433591156212500000000 : Int) * 2204517227842938023919 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G024082P03AtanMagnitude) = q11EdgeS003G024082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G024082P03AtanIndex_exact : atIdx q11EdgeS003G024082P03AtanReduced = q11EdgeS003G024082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G024082P03AtanReduced = N3.frac (433591156212500000000) (2204517227842938023919) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2204517227842938023919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2204517227842938023918 rfl
  have hInt12 : (1 : Int) * 2204517227842938023919 ≤ (433591156212500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1264212021857061976081 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G024082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2204517227842938023919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2204517227842938023918 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (433591156212500000000 : Int) * 8 < (3 : Int) * 2204517227842938023919 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3144822433828814071756 rfl
  have hBridge25 : q11EdgeS003G024082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G024082P03AtanIndex]
theorem q11EdgeS003G024082P03AtanRatio_exact : (q11EdgeS003G024082P03AtanReduced - (q11EdgeS003G024082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G024082P03AtanReduced * ((q11EdgeS003G024082P03AtanIndex : Rat) / 4)) = q11EdgeS003G024082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G024082P03AtanReduced = N3.frac (433591156212500000000) (2204517227842938023919) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G024082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G024082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G024082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G024082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2204517227842938023919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8818068911371752095676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((433591156212500000000 : Int) * 4 - (1 : Int) * 2204517227842938023919) * (8818068911371752095676 : Int) = (-470152602992938023919 : Int) * 2204517227842938023919 * 4 := rfl
  have hBridge16 : (q11EdgeS003G024082P03AtanReduced - ((q11EdgeS003G024082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-470152602992938023919) (8818068911371752095676) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2204517227842938023919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2204517227842938023919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (433591156212500000000 : Int) * (1 : Int) * (2204517227842938023919 : Int) = (108397789053125000000 : Int) * 2204517227842938023919 * 4 := rfl
  have hBridge22 : (q11EdgeS003G024082P03AtanReduced * ((q11EdgeS003G024082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (108397789053125000000) (2204517227842938023919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2204517227842938023919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2204517227842938023919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2204517227842938023919 + (108397789053125000000 : Int) * 1) * (2204517227842938023919 : Int) = (2312915016896063023919 : Int) * 1 * 2204517227842938023919 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G024082P03AtanReduced * ((q11EdgeS003G024082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2312915016896063023919) (2204517227842938023919) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8818068911371752095676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2204517227842938023919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9251660067584252095676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2312915016896063023919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-470152602992938023919 : Int) * 2204517227842938023919 * (9251660067584252095676 : Int) = (-470152602992938023919 : Int) * 8818068911371752095676 * (2312915016896063023919 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G024082P03AtanReduced - ((q11EdgeS003G024082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082P03AtanReduced * ((q11EdgeS003G024082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-470152602992938023919) (9251660067584252095676) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G024082P03AtanRatio = N3.frac (-470152602992938023919) (9251660067584252095676) := rfl
  have hInt35 : (9251660067584252095676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9251660067584252095676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-470152602992938023919 : Int) * 9251660067584252095676 = (-470152602992938023919 : Int) * 9251660067584252095676 := rfl
  have hBridge38 : ((q11EdgeS003G024082P03AtanReduced - ((q11EdgeS003G024082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082P03AtanReduced * ((q11EdgeS003G024082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G024082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G024082P03AtanDown_exact : rdn q11EdgeS003G024082P03AtanRatio = q11EdgeS003G024082P03AtanDown := by
  have hBridge1 : q11EdgeS003G024082P03AtanRatio = N3.frac (-470152602992938023919) (9251660067584252095676) := rfl
  have hInt2 : 0 < (9251660067584252095676 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-55875188890 : Int) * 9251660067584252095676 ≤ (-470152602992938023919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2451475723410339465496 rfl
  have hInt4 : (-470152602992938023919 : Int) * 1099511627776 < ((-55875188890 : Int)+1) * 9251660067584252095676 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6800184344173912630179 rfl
  have hBridge5 : (rdn q11EdgeS003G024082P03AtanRatio) = N3.frac (-55875188890) 1099511627776 := root129_rdn_cert (-55875188890 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082P03AtanDown = N3.frac (-27937594445) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-55875188890 : Int) * 549755813888 = (-27937594445 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G024082P03AtanRatio) = q11EdgeS003G024082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G024082P03AtanUp_exact : rup q11EdgeS003G024082P03AtanRatio = q11EdgeS003G024082P03AtanUp := by
  have hBridge1 : q11EdgeS003G024082P03AtanRatio = N3.frac (-470152602992938023919) (9251660067584252095676) := rfl
  have hInt2 : 0 < (9251660067584252095676 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-55875188889 : Int)-1) * 9251660067584252095676 < (-470152602992938023919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2451475723410339465495 rfl
  have hInt4 : (-470152602992938023919 : Int) * 1099511627776 ≤ (-55875188889 : Int) * 9251660067584252095676 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6800184344173912630180 rfl
  have hBridge5 : (rup q11EdgeS003G024082P03AtanRatio) = N3.frac (-55875188889) 1099511627776 := root129_rup_cert (-55875188889 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082P03AtanUp = N3.frac (-55875188889) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-55875188889 : Int) * 1099511627776 = (-55875188889 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G024082P03AtanRatio) = q11EdgeS003G024082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G024082P03AtanH0 : Rat := ((1746055756361932719264035059455666552897080137653438367435904362174834030146067354179791396076927253759228317639272680457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS003G024082P03AtanH1 : Rat := ((1924413565595228967619554636063900885242056203278543607828906754398761299394835837774737747381791 : Rat) / (693 * 2 ^ 312))
def q11EdgeS003G024082P03AtanH2 : Rat := ((19096420724649055211305081313309816165323335427449065437019086907550108637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G024082P03AtanH3 : Rat := ((9024915889437481220739533867867522313978262097839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G024082P03AtanH4 : Rat := ((3317521421289870576719759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G024082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082P03AtanP1 : Rat := ((780509183373294858025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G024082P03AtanP2 : Rat := ((609194585330047618449736538177904906900625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G024082P03AtanP3 : Rat := ((475481968311388458267678465474168639154473885352794652158765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G024082P03AtanP4 : Rat := ((371118042795448669012382617913593742366209869509622205799548950971820048743625390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G024082P03AtanP5 : Rat := ((289661040517371133865135059006292802769195749831614579283212011176852279529970480966374829192144541015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G024082P03AtanP6 : Rat := ((226083102189272217996166027052077248697369181659452137124054514489478575185862668966720212829309142388230680868081523681640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G024082P03AtanH6_exact : hsum (-q11EdgeS003G024082P03AtanDown ^ 2) 6 0 = q11EdgeS003G024082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G024082P03AtanDown = N3.frac (-27937594445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27937594445 : Int) * (-27937594445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (780509183373294858025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P03AtanDown ^ 2) = (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) := pow_two q11EdgeS003G024082P03AtanDown
  have hBridge8 : (q11EdgeS003G024082P03AtanDown ^ 2) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P03AtanDown ^ 2)) = N3.frac (-780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G024082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G024082P03AtanH5_exact : hsum (-q11EdgeS003G024082P03AtanDown ^ 2) 5 1 = q11EdgeS003G024082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G024082P03AtanDown = N3.frac (-27937594445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27937594445 : Int) * (-27937594445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (780509183373294858025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P03AtanDown ^ 2) = (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) := pow_two q11EdgeS003G024082P03AtanDown
  have hBridge8 : (q11EdgeS003G024082P03AtanDown ^ 2) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P03AtanDown ^ 2)) = N3.frac (-780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-780509183373294858025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P03AtanDown ^ 2)) * q11EdgeS003G024082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082P03AtanDown ^ 2)) * q11EdgeS003G024082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082P03AtanDown ^ 2)) * q11EdgeS003G024082P03AtanH6)) = q11EdgeS003G024082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P03AtanDown ^ 2) 5 0 q11EdgeS003G024082P03AtanH6 q11EdgeS003G024082P03AtanH5 q11EdgeS003G024082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ba4ecd1ecce25327 : q11EdgeS003G024082P03AtanH4 = N3.frac (3317521421289870576719759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G024082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P03AtanH4_exact : hsum (-q11EdgeS003G024082P03AtanDown ^ 2) 4 2 = q11EdgeS003G024082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G024082P03AtanDown = N3.frac (-27937594445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27937594445 : Int) * (-27937594445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (780509183373294858025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P03AtanDown ^ 2) = (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) := pow_two q11EdgeS003G024082P03AtanDown
  have hBridge8 : (q11EdgeS003G024082P03AtanDown ^ 2) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P03AtanDown ^ 2)) = N3.frac (-780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P03AtanH4 = N3.frac (3317521421289870576719759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ba4ecd1ecce25327
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-780509183373294858025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-780509183373294858025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P03AtanDown ^ 2)) * q11EdgeS003G024082P03AtanH5) = N3.frac (-780509183373294858025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-780509183373294858025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3317521421289870576719759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082P03AtanDown ^ 2)) * q11EdgeS003G024082P03AtanH5)) = N3.frac (3317521421289870576719759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3317521421289870576719759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3317521421289870576719759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082P03AtanDown ^ 2)) * q11EdgeS003G024082P03AtanH5)) = q11EdgeS003G024082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P03AtanDown ^ 2) 4 1 q11EdgeS003G024082P03AtanH5 q11EdgeS003G024082P03AtanH4 q11EdgeS003G024082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0dc1aab83626cd0f : q11EdgeS003G024082P03AtanH3 = N3.frac (9024915889437481220739533867867522313978262097839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G024082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P03AtanH3_exact : hsum (-q11EdgeS003G024082P03AtanDown ^ 2) 3 3 = q11EdgeS003G024082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G024082P03AtanDown = N3.frac (-27937594445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27937594445 : Int) * (-27937594445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (780509183373294858025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P03AtanDown ^ 2) = (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) := pow_two q11EdgeS003G024082P03AtanDown
  have hBridge8 : (q11EdgeS003G024082P03AtanDown ^ 2) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P03AtanDown ^ 2)) = N3.frac (-780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P03AtanH3 = N3.frac (9024915889437481220739533867867522313978262097839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0dc1aab83626cd0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P03AtanH4 = N3.frac (3317521421289870576719759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ba4ecd1ecce25327
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-780509183373294858025 : Int) * (3317521421289870576719759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2589355935354369377966576366354124306117215975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P03AtanDown ^ 2)) * q11EdgeS003G024082P03AtanH4) = N3.frac (-2589355935354369377966576366354124306117215975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2589355935354369377966576366354124306117215975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9024915889437481220739533867867522313978262097839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082P03AtanDown ^ 2)) * q11EdgeS003G024082P03AtanH4)) = N3.frac (9024915889437481220739533867867522313978262097839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9024915889437481220739533867867522313978262097839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9024915889437481220739533867867522313978262097839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082P03AtanDown ^ 2)) * q11EdgeS003G024082P03AtanH4)) = q11EdgeS003G024082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P03AtanDown ^ 2) 3 2 q11EdgeS003G024082P03AtanH4 q11EdgeS003G024082P03AtanH3 q11EdgeS003G024082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_56058da44c75887b : q11EdgeS003G024082P03AtanH2 = N3.frac (19096420724649055211305081313309816165323335427449065437019086907550108637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G024082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P03AtanH2_exact : hsum (-q11EdgeS003G024082P03AtanDown ^ 2) 2 4 = q11EdgeS003G024082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G024082P03AtanDown = N3.frac (-27937594445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27937594445 : Int) * (-27937594445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (780509183373294858025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P03AtanDown ^ 2) = (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) := pow_two q11EdgeS003G024082P03AtanDown
  have hBridge8 : (q11EdgeS003G024082P03AtanDown ^ 2) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P03AtanDown ^ 2)) = N3.frac (-780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P03AtanH2 = N3.frac (19096420724649055211305081313309816165323335427449065437019086907550108637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_56058da44c75887b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P03AtanH3 = N3.frac (9024915889437481220739533867867522313978262097839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0dc1aab83626cd0f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-780509183373294858025 : Int) * (9024915889437481220739533867867522313978262097839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-7044029730877521492812387384419677774227728681449218778286048164307975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P03AtanDown ^ 2)) * q11EdgeS003G024082P03AtanH3) = N3.frac (-7044029730877521492812387384419677774227728681449218778286048164307975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-7044029730877521492812387384419677774227728681449218778286048164307975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19096420724649055211305081313309816165323335427449065437019086907550108637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082P03AtanDown ^ 2)) * q11EdgeS003G024082P03AtanH3)) = N3.frac (19096420724649055211305081313309816165323335427449065437019086907550108637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19096420724649055211305081313309816165323335427449065437019086907550108637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19096420724649055211305081313309816165323335427449065437019086907550108637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082P03AtanDown ^ 2)) * q11EdgeS003G024082P03AtanH3)) = q11EdgeS003G024082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P03AtanDown ^ 2) 2 3 q11EdgeS003G024082P03AtanH3 q11EdgeS003G024082P03AtanH2 q11EdgeS003G024082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e7309c4e68b7650a : q11EdgeS003G024082P03AtanH1 = N3.frac (1924413565595228967619554636063900885242056203278543607828906754398761299394835837774737747381791) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G024082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P03AtanH1_exact : hsum (-q11EdgeS003G024082P03AtanDown ^ 2) 1 5 = q11EdgeS003G024082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G024082P03AtanDown = N3.frac (-27937594445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27937594445 : Int) * (-27937594445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (780509183373294858025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P03AtanDown ^ 2) = (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) := pow_two q11EdgeS003G024082P03AtanDown
  have hBridge8 : (q11EdgeS003G024082P03AtanDown ^ 2) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P03AtanDown ^ 2)) = N3.frac (-780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P03AtanH1 = N3.frac (1924413565595228967619554636063900885242056203278543607828906754398761299394835837774737747381791) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e7309c4e68b7650a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P03AtanH2 = N3.frac (19096420724649055211305081313309816165323335427449065437019086907550108637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_56058da44c75887b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-780509183373294858025 : Int) * (19096420724649055211305081313309816165323335427449065437019086907550108637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-2980986349029739541578231612530905668977955566717290052994071409569781290039033535044448252385 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P03AtanDown ^ 2)) * q11EdgeS003G024082P03AtanH2) = N3.frac (-2980986349029739541578231612530905668977955566717290052994071409569781290039033535044448252385) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-2980986349029739541578231612530905668977955566717290052994071409569781290039033535044448252385 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1924413565595228967619554636063900885242056203278543607828906754398761299394835837774737747381791 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082P03AtanDown ^ 2)) * q11EdgeS003G024082P03AtanH2)) = N3.frac (1924413565595228967619554636063900885242056203278543607828906754398761299394835837774737747381791) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1924413565595228967619554636063900885242056203278543607828906754398761299394835837774737747381791 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1924413565595228967619554636063900885242056203278543607828906754398761299394835837774737747381791 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082P03AtanDown ^ 2)) * q11EdgeS003G024082P03AtanH2)) = q11EdgeS003G024082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P03AtanDown ^ 2) 1 4 q11EdgeS003G024082P03AtanH2 q11EdgeS003G024082P03AtanH1 q11EdgeS003G024082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b97b5aafe7162089 : q11EdgeS003G024082P03AtanH0 = N3.frac (1746055756361932719264035059455666552897080137653438367435904362174834030146067354179791396076927253759228317639272680457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G024082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P03AtanH0_exact : hsum (-q11EdgeS003G024082P03AtanDown ^ 2) 0 6 = q11EdgeS003G024082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G024082P03AtanDown = N3.frac (-27937594445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27937594445 : Int) * (-27937594445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (780509183373294858025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P03AtanDown ^ 2) = (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) := pow_two q11EdgeS003G024082P03AtanDown
  have hBridge8 : (q11EdgeS003G024082P03AtanDown ^ 2) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P03AtanDown ^ 2)) = N3.frac (-780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P03AtanH0 = N3.frac (1746055756361932719264035059455666552897080137653438367435904362174834030146067354179791396076927253759228317639272680457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b97b5aafe7162089
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P03AtanH1 = N3.frac (1924413565595228967619554636063900885242056203278543607828906754398761299394835837774737747381791) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e7309c4e68b7650a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-780509183373294858025 : Int) * (1924413565595228967619554636063900885242056203278543607828906754398761299394835837774737747381791 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-1502022460555222758964927065903006585816458470245123180938346890272221863376930857654140859728524741827246986815222775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P03AtanDown ^ 2)) * q11EdgeS003G024082P03AtanH1) = N3.frac (-1502022460555222758964927065903006585816458470245123180938346890272221863376930857654140859728524741827246986815222775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-1502022460555222758964927065903006585816458470245123180938346890272221863376930857654140859728524741827246986815222775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1746055756361932719264035059455666552897080137653438367435904362174834030146067354179791396076927253759228317639272680457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082P03AtanDown ^ 2)) * q11EdgeS003G024082P03AtanH1)) = N3.frac (1746055756361932719264035059455666552897080137653438367435904362174834030146067354179791396076927253759228317639272680457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1746055756361932719264035059455666552897080137653438367435904362174834030146067354179791396076927253759228317639272680457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1746055756361932719264035059455666552897080137653438367435904362174834030146067354179791396076927253759228317639272680457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082P03AtanDown ^ 2)) * q11EdgeS003G024082P03AtanH1)) = q11EdgeS003G024082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P03AtanDown ^ 2) 0 5 q11EdgeS003G024082P03AtanH1 q11EdgeS003G024082P03AtanH0 q11EdgeS003G024082P03AtanH1_exact hBridge33
theorem q11EdgeS003G024082P03AtanP0_exact : (q11EdgeS003G024082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G024082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G024082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e4850e79585df739 : q11EdgeS003G024082P03AtanP1 = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G024082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P03AtanP1_exact : (q11EdgeS003G024082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G024082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G024082P03AtanP1 = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e4850e79585df739
  have hBridge2 : q11EdgeS003G024082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082P03AtanDown = N3.frac (-27937594445) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27937594445 : Int) * (-27937594445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (780509183373294858025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P03AtanDown ^ 2) = (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) := pow_two q11EdgeS003G024082P03AtanDown
  have hBridge10 : (q11EdgeS003G024082P03AtanDown ^ 2) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (780509183373294858025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (780509183373294858025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P03AtanP0 * (q11EdgeS003G024082P03AtanDown ^ 2)) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (780509183373294858025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (780509183373294858025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P03AtanP0 * (q11EdgeS003G024082P03AtanDown ^ 2)) = q11EdgeS003G024082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P03AtanDown ^ 2) 0 q11EdgeS003G024082P03AtanP0 q11EdgeS003G024082P03AtanP1 q11EdgeS003G024082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2fd2f3466794d598 : q11EdgeS003G024082P03AtanP2 = N3.frac (609194585330047618449736538177904906900625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G024082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P03AtanP2_exact : (q11EdgeS003G024082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G024082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G024082P03AtanP2 = N3.frac (609194585330047618449736538177904906900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2fd2f3466794d598
  have hBridge2 : q11EdgeS003G024082P03AtanP1 = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e4850e79585df739
  have hBridge3 : q11EdgeS003G024082P03AtanDown = N3.frac (-27937594445) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27937594445 : Int) * (-27937594445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (780509183373294858025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P03AtanDown ^ 2) = (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) := pow_two q11EdgeS003G024082P03AtanDown
  have hBridge10 : (q11EdgeS003G024082P03AtanDown ^ 2) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (780509183373294858025 : Int) * (780509183373294858025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (609194585330047618449736538177904906900625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P03AtanP1 * (q11EdgeS003G024082P03AtanDown ^ 2)) = N3.frac (609194585330047618449736538177904906900625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (609194585330047618449736538177904906900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (609194585330047618449736538177904906900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P03AtanP1 * (q11EdgeS003G024082P03AtanDown ^ 2)) = q11EdgeS003G024082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P03AtanDown ^ 2) 1 q11EdgeS003G024082P03AtanP1 q11EdgeS003G024082P03AtanP2 q11EdgeS003G024082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_53671a5458cda608 : q11EdgeS003G024082P03AtanP3 = N3.frac (475481968311388458267678465474168639154473885352794652158765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G024082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P03AtanP3_exact : (q11EdgeS003G024082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G024082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G024082P03AtanP3 = N3.frac (475481968311388458267678465474168639154473885352794652158765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_53671a5458cda608
  have hBridge2 : q11EdgeS003G024082P03AtanP2 = N3.frac (609194585330047618449736538177904906900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2fd2f3466794d598
  have hBridge3 : q11EdgeS003G024082P03AtanDown = N3.frac (-27937594445) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27937594445 : Int) * (-27937594445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (780509183373294858025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P03AtanDown ^ 2) = (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) := pow_two q11EdgeS003G024082P03AtanDown
  have hBridge10 : (q11EdgeS003G024082P03AtanDown ^ 2) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (609194585330047618449736538177904906900625 : Int) * (780509183373294858025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (475481968311388458267678465474168639154473885352794652158765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P03AtanP2 * (q11EdgeS003G024082P03AtanDown ^ 2)) = N3.frac (475481968311388458267678465474168639154473885352794652158765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (475481968311388458267678465474168639154473885352794652158765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (475481968311388458267678465474168639154473885352794652158765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P03AtanP2 * (q11EdgeS003G024082P03AtanDown ^ 2)) = q11EdgeS003G024082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P03AtanDown ^ 2) 2 q11EdgeS003G024082P03AtanP2 q11EdgeS003G024082P03AtanP3 q11EdgeS003G024082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e336b4bfb03870af : q11EdgeS003G024082P03AtanP4 = N3.frac (371118042795448669012382617913593742366209869509622205799548950971820048743625390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G024082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P03AtanP4_exact : (q11EdgeS003G024082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G024082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G024082P03AtanP4 = N3.frac (371118042795448669012382617913593742366209869509622205799548950971820048743625390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e336b4bfb03870af
  have hBridge2 : q11EdgeS003G024082P03AtanP3 = N3.frac (475481968311388458267678465474168639154473885352794652158765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_53671a5458cda608
  have hBridge3 : q11EdgeS003G024082P03AtanDown = N3.frac (-27937594445) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27937594445 : Int) * (-27937594445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (780509183373294858025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P03AtanDown ^ 2) = (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) := pow_two q11EdgeS003G024082P03AtanDown
  have hBridge10 : (q11EdgeS003G024082P03AtanDown ^ 2) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (475481968311388458267678465474168639154473885352794652158765625 : Int) * (780509183373294858025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (371118042795448669012382617913593742366209869509622205799548950971820048743625390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P03AtanP3 * (q11EdgeS003G024082P03AtanDown ^ 2)) = N3.frac (371118042795448669012382617913593742366209869509622205799548950971820048743625390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (371118042795448669012382617913593742366209869509622205799548950971820048743625390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (371118042795448669012382617913593742366209869509622205799548950971820048743625390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P03AtanP3 * (q11EdgeS003G024082P03AtanDown ^ 2)) = q11EdgeS003G024082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P03AtanDown ^ 2) 3 q11EdgeS003G024082P03AtanP3 q11EdgeS003G024082P03AtanP4 q11EdgeS003G024082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_65957bc99f1e3f7c : q11EdgeS003G024082P03AtanP5 = N3.frac (289661040517371133865135059006292802769195749831614579283212011176852279529970480966374829192144541015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G024082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P03AtanP5_exact : (q11EdgeS003G024082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G024082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G024082P03AtanP5 = N3.frac (289661040517371133865135059006292802769195749831614579283212011176852279529970480966374829192144541015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_65957bc99f1e3f7c
  have hBridge2 : q11EdgeS003G024082P03AtanP4 = N3.frac (371118042795448669012382617913593742366209869509622205799548950971820048743625390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e336b4bfb03870af
  have hBridge3 : q11EdgeS003G024082P03AtanDown = N3.frac (-27937594445) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27937594445 : Int) * (-27937594445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (780509183373294858025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P03AtanDown ^ 2) = (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) := pow_two q11EdgeS003G024082P03AtanDown
  have hBridge10 : (q11EdgeS003G024082P03AtanDown ^ 2) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (371118042795448669012382617913593742366209869509622205799548950971820048743625390625 : Int) * (780509183373294858025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (289661040517371133865135059006292802769195749831614579283212011176852279529970480966374829192144541015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P03AtanP4 * (q11EdgeS003G024082P03AtanDown ^ 2)) = N3.frac (289661040517371133865135059006292802769195749831614579283212011176852279529970480966374829192144541015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (289661040517371133865135059006292802769195749831614579283212011176852279529970480966374829192144541015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (289661040517371133865135059006292802769195749831614579283212011176852279529970480966374829192144541015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P03AtanP4 * (q11EdgeS003G024082P03AtanDown ^ 2)) = q11EdgeS003G024082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P03AtanDown ^ 2) 4 q11EdgeS003G024082P03AtanP4 q11EdgeS003G024082P03AtanP5 q11EdgeS003G024082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_471c728debbce2dd : q11EdgeS003G024082P03AtanP6 = N3.frac (226083102189272217996166027052077248697369181659452137124054514489478575185862668966720212829309142388230680868081523681640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G024082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P03AtanP6_exact : (q11EdgeS003G024082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G024082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G024082P03AtanP6 = N3.frac (226083102189272217996166027052077248697369181659452137124054514489478575185862668966720212829309142388230680868081523681640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_471c728debbce2dd
  have hBridge2 : q11EdgeS003G024082P03AtanP5 = N3.frac (289661040517371133865135059006292802769195749831614579283212011176852279529970480966374829192144541015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_65957bc99f1e3f7c
  have hBridge3 : q11EdgeS003G024082P03AtanDown = N3.frac (-27937594445) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27937594445 : Int) * (-27937594445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (780509183373294858025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P03AtanDown ^ 2) = (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanDown) := pow_two q11EdgeS003G024082P03AtanDown
  have hBridge10 : (q11EdgeS003G024082P03AtanDown ^ 2) = N3.frac (780509183373294858025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (289661040517371133865135059006292802769195749831614579283212011176852279529970480966374829192144541015625 : Int) * (780509183373294858025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (226083102189272217996166027052077248697369181659452137124054514489478575185862668966720212829309142388230680868081523681640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P03AtanP5 * (q11EdgeS003G024082P03AtanDown ^ 2)) = N3.frac (226083102189272217996166027052077248697369181659452137124054514489478575185862668966720212829309142388230680868081523681640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (226083102189272217996166027052077248697369181659452137124054514489478575185862668966720212829309142388230680868081523681640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (226083102189272217996166027052077248697369181659452137124054514489478575185862668966720212829309142388230680868081523681640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P03AtanP5 * (q11EdgeS003G024082P03AtanDown ^ 2)) = q11EdgeS003G024082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P03AtanDown ^ 2) 5 q11EdgeS003G024082P03AtanP5 q11EdgeS003G024082P03AtanP6 q11EdgeS003G024082P03AtanP5_exact hBridge19
def q11EdgeS003G024082P03AtanSeries : QI := ⟨((-191659402786750296570784351845818723457069041134834606101057274057106715168639136324019908314288943191300963859195791311535320500963093122251274967530383905 : Rat) / (9009 * 2 ^ 507)), ((-191659402783317202771364968594327823086465254434361390467306008661284269714840972741640443066058105252731155426074741485253375175784807278320383060508366303 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G024082P03AtanShifted : QI := ⟨((349552966830658768212658566298088710693136509826437844767281662408256618007602778783608066555189776520268533952716030236552198209835747932697635498194180693371218416189547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((349552966832295794907418324820143480185277606967239033650541014049520460566483888210957658290750253053774600170201768937197484716645180032011244479642744873526239986630549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G024082P03AtanPositive : QI := ⟨((2477763070577432834239672572136081917389116047077185594997869914499383000637703325242241309934333652157001379565864282626551198811154148020613727685715524675239009004109931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2477763070579069860943431957118871654565262523239812907160645784754172835227973281085355693348302854601439873841749701061013727181154860844940165727290395467337828397137813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G024082P03AtanValue : QI := ⟨((378394775447 : Rat) / 274877906944), ((756789550895 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_08c0b2f50db03db5 : q11EdgeS003G024082P03AtanSeries.lo = N3.frac (-191659402786750296570784351845818723457069041134834606101057274057106715168639136324019908314288943191300963859195791311535320500963093122251274967530383905) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G024082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_89b23de601c03924 : q11EdgeS003G024082P03AtanSeries.hi = N3.frac (-191659402783317202771364968594327823086465254434361390467306008661284269714840972741640443066058105252731155426074741485253375175784807278320383060508366303) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G024082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P03AtanSeries_exact : atser q11EdgeS003G024082P03AtanRatio = q11EdgeS003G024082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G024082P03AtanRatio q11EdgeS003G024082P03AtanDown q11EdgeS003G024082P03AtanUp q11EdgeS003G024082P03AtanH0 q11EdgeS003G024082P03AtanP6 q11EdgeS003G024082P03AtanSeries
    q11EdgeS003G024082P03AtanDown_exact q11EdgeS003G024082P03AtanUp_exact q11EdgeS003G024082P03AtanH0_exact q11EdgeS003G024082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P03AtanDown = N3.frac (-27937594445) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G024082P03AtanUp = N3.frac (-55875188889) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G024082P03AtanH0 = N3.frac (1746055756361932719264035059455666552897080137653438367435904362174834030146067354179791396076927253759228317639272680457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b97b5aafe7162089
  have hBridge7 : q11EdgeS003G024082P03AtanP6 = N3.frac (226083102189272217996166027052077248697369181659452137124054514489478575185862668966720212829309142388230680868081523681640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_471c728debbce2dd
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-27937594445 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27937594444 rfl
  have hBridge11 : q11EdgeS003G024082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-27937594445 : Int) * (1746055756361932719264035059455666552897080137653438367435904362174834030146067354179791396076927253759228317639272680457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (-48780597599597404947174650365333874611989764710426535069227190602246911319405733852729187638297557637292922414365639951375743261365 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanH0) = N3.frac (-48780597599597404947174650365333874611989764710426535069227190602246911319405733852729187638297557637292922414365639951375743261365) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G024082P03AtanDown) = N3.frac (27937594445) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-27937594445) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (27937594445 : Int) * (226083102189272217996166027052077248697369181659452137124054514489478575185862668966720212829309142388230680868081523681640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6316218019831378856082517028667833068918504735643305907860363679878428653059071743057516507809324829573147503198682153815339073486328125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G024082P03AtanDown) * q11EdgeS003G024082P03AtanP6) = N3.frac (6316218019831378856082517028667833068918504735643305907860363679878428653059071743057516507809324829573147503198682153815339073486328125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (6316218019831378856082517028667833068918504735643305907860363679878428653059071743057516507809324829573147503198682153815339073486328125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6316218019831378856082517028667833068918504735643305907860363679878428653059071743057516507809324829573147503198682153815339073486328125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G024082P03AtanDown) * q11EdgeS003G024082P03AtanP6) / (13 : Rat)) = N3.frac (6316218019831378856082517028667833068918504735643305907860363679878428653059071743057516507809324829573147503198682153815339073486328125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-48780597599597404947174650365333874611989764710426535069227190602246911319405733852729187638297557637292922414365639951375743261365 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6316218019831378856082517028667833068918504735643305907860363679878428653059071743057516507809324829573147503198682153815339073486328125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-191659402786750296570784351845818723457069041134834606101057274057106715168639136324019908314288943191300963859195791311535320500963093122251274967530383905 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanH0) - (((-q11EdgeS003G024082P03AtanDown) * q11EdgeS003G024082P03AtanP6) / (13 : Rat))) = N3.frac (-191659402786750296570784351845818723457069041134834606101057274057106715168639136324019908314288943191300963859195791311535320500963093122251274967530383905) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-48780597599597404947174650365333874611989764710426535069227190602246911319405733852729187638297557637292922414365639951375743261365 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6316218019831378856082517028667833068918504735643305907860363679878428653059071743057516507809324829573147503198682153815339073486328125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-191659402786750287816506176359527628926700439401217972580009710455484726874175076012517795174415507313583084035471577523152881067589627934191319115479602655 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanH0) + (((-q11EdgeS003G024082P03AtanDown) * q11EdgeS003G024082P03AtanP6) / (13 : Rat))) = N3.frac (-191659402786750287816506176359527628926700439401217972580009710455484726874175076012517795174415507313583084035471577523152881067589627934191319115479602655) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-55875188889 : Int) * 549755813888 - (-27937594445 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G024082P03AtanUp - q11EdgeS003G024082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-191659402786750287816506176359527628926700439401217972580009710455484726874175076012517795174415507313583084035471577523152881067589627934191319115479602655 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-191659402783317202771364968594327823086465254434361390467306008661284269714840972741640443066058105252731155426074741485253375175784807278320383060508366303 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanH0) + (((-q11EdgeS003G024082P03AtanDown) * q11EdgeS003G024082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G024082P03AtanUp - q11EdgeS003G024082P03AtanDown)) = N3.frac (-191659402783317202771364968594327823086465254434361390467306008661284269714840972741640443066058105252731155426074741485253375175784807278320383060508366303) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G024082P03AtanSeries.lo = N3.frac (-191659402786750296570784351845818723457069041134834606101057274057106715168639136324019908314288943191300963859195791311535320500963093122251274967530383905) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_08c0b2f50db03db5
  have hBridge53 : q11EdgeS003G024082P03AtanSeries.hi = N3.frac (-191659402783317202771364968594327823086465254434361390467306008661284269714840972741640443066058105252731155426074741485253375175784807278320383060508366303) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89b23de601c03924
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-191659402786750296570784351845818723457069041134834606101057274057106715168639136324019908314288943191300963859195791311535320500963093122251274967530383905 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-191659402786750296570784351845818723457069041134834606101057274057106715168639136324019908314288943191300963859195791311535320500963093122251274967530383905 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanH0) - (((-q11EdgeS003G024082P03AtanDown) * q11EdgeS003G024082P03AtanP6) / (13 : Rat))) = q11EdgeS003G024082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-191659402783317202771364968594327823086465254434361390467306008661284269714840972741640443066058105252731155426074741485253375175784807278320383060508366303 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-191659402783317202771364968594327823086465254434361390467306008661284269714840972741640443066058105252731155426074741485253375175784807278320383060508366303 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G024082P03AtanDown * q11EdgeS003G024082P03AtanH0) + (((-q11EdgeS003G024082P03AtanDown) * q11EdgeS003G024082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G024082P03AtanUp - q11EdgeS003G024082P03AtanDown)) = q11EdgeS003G024082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_32e00ae050ce76da : q11EdgeS003G024082P03AtanShifted.lo = N3.frac (349552966830658768212658566298088710693136509826437844767281662408256618007602778783608066555189776520268533952716030236552198209835747932697635498194180693371218416189547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G024082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7846d64e05e4e6e3 : q11EdgeS003G024082P03AtanShifted.hi = N3.frac (349552966832295794907418324820143480185277606967239033650541014049520460566483888210957658290750253053774600170201768937197484716645180032011244479642744873526239986630549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G024082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P03AtanShifted_exact : atanS q11EdgeS003G024082P03AtanReduced = q11EdgeS003G024082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G024082P03AtanReduced q11EdgeS003G024082P03AtanRatio q11EdgeS003G024082P03AtanIndex q11EdgeS003G024082P03AtanSeries q11EdgeS003G024082P03AtanShifted
    q11EdgeS003G024082P03AtanIndex_exact q11EdgeS003G024082P03AtanRatio_exact q11EdgeS003G024082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G024082P03AtanSeries.lo = N3.frac (-191659402786750296570784351845818723457069041134834606101057274057106715168639136324019908314288943191300963859195791311535320500963093122251274967530383905) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_08c0b2f50db03db5
  have hBridge9 : q11EdgeS003G024082P03AtanSeries.hi = N3.frac (-191659402783317202771364968594327823086465254434361390467306008661284269714840972741640443066058105252731155426074741485253375175784807278320383060508366303) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89b23de601c03924
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-191659402786750296570784351845818723457069041134834606101057274057106715168639136324019908314288943191300963859195791311535320500963093122251274967530383905 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (349552966830658768212658566298088710693136509826437844767281662408256618007602778783608066555189776520268533952716030236552198209835747932697635498194180693371218416189547 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G024082P03AtanSeries.lo) = N3.frac (349552966830658768212658566298088710693136509826437844767281662408256618007602778783608066555189776520268533952716030236552198209835747932697635498194180693371218416189547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-191659402783317202771364968594327823086465254434361390467306008661284269714840972741640443066058105252731155426074741485253375175784807278320383060508366303 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (349552966832295794907418324820143480185277606967239033650541014049520460566483888210957658290750253053774600170201768937197484716645180032011244479642744873526239986630549 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G024082P03AtanSeries.hi) = N3.frac (349552966832295794907418324820143480185277606967239033650541014049520460566483888210957658290750253053774600170201768937197484716645180032011244479642744873526239986630549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G024082P03AtanShifted.lo = N3.frac (349552966830658768212658566298088710693136509826437844767281662408256618007602778783608066555189776520268533952716030236552198209835747932697635498194180693371218416189547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_32e00ae050ce76da
  have hBridge21 : q11EdgeS003G024082P03AtanShifted.hi = N3.frac (349552966832295794907418324820143480185277606967239033650541014049520460566483888210957658290750253053774600170201768937197484716645180032011244479642744873526239986630549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7846d64e05e4e6e3
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (349552966830658768212658566298088710693136509826437844767281662408256618007602778783608066555189776520268533952716030236552198209835747932697635498194180693371218416189547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (349552966830658768212658566298088710693136509826437844767281662408256618007602778783608066555189776520268533952716030236552198209835747932697635498194180693371218416189547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G024082P03AtanSeries.lo) = q11EdgeS003G024082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (349552966832295794907418324820143480185277606967239033650541014049520460566483888210957658290750253053774600170201768937197484716645180032011244479642744873526239986630549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (349552966832295794907418324820143480185277606967239033650541014049520460566483888210957658290750253053774600170201768937197484716645180032011244479642744873526239986630549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G024082P03AtanSeries.hi) = q11EdgeS003G024082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G024082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9ede6633d1540d68 : q11EdgeS003G024082P03AtanPositive.lo = N3.frac (2477763070577432834239672572136081917389116047077185594997869914499383000637703325242241309934333652157001379565864282626551198811154148020613727685715524675239009004109931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G024082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7658994c8989f583 : q11EdgeS003G024082P03AtanPositive.hi = N3.frac (2477763070579069860943431957118871654565262523239812907160645784754172835227973281085355693348302854601439873841749701061013727181154860844940165727290395467337828397137813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G024082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P03AtanPositive_exact : atanP q11EdgeS003G024082P03AtanMagnitude = q11EdgeS003G024082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G024082P03AtanMagnitude q11EdgeS003G024082P03AtanReduced q11EdgeS003G024082P03AtanShifted q11EdgeS003G024082P03AtanPositive
    q11EdgeS003G024082P03AtanReduced_exact q11EdgeS003G024082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P03AtanMagnitude = N3.frac (2204517227842938023919) (433591156212500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (433591156212500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 433591156212499999999 rfl
  have hInt7 : (1 : Int) * 433591156212500000000 < (2204517227842938023919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1770926071630438023918 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G024082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G024082P03AtanShifted.lo = N3.frac (349552966830658768212658566298088710693136509826437844767281662408256618007602778783608066555189776520268533952716030236552198209835747932697635498194180693371218416189547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_32e00ae050ce76da
  have hBridge24 : q11EdgeS003G024082P03AtanShifted.hi = N3.frac (349552966832295794907418324820143480185277606967239033650541014049520460566483888210957658290750253053774600170201768937197484716645180032011244479642744873526239986630549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7846d64e05e4e6e3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (349552966832295794907418324820143480185277606967239033650541014049520460566483888210957658290750253053774600170201768937197484716645180032011244479642744873526239986630549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2477763070577432834239672572136081917389116047077185594997869914499383000637703325242241309934333652157001379565864282626551198811154148020613727685715524675239009004109931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082P03AtanShifted.hi) = N3.frac (2477763070577432834239672572136081917389116047077185594997869914499383000637703325242241309934333652157001379565864282626551198811154148020613727685715524675239009004109931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (349552966830658768212658566298088710693136509826437844767281662408256618007602778783608066555189776520268533952716030236552198209835747932697635498194180693371218416189547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2477763070579069860943431957118871654565262523239812907160645784754172835227973281085355693348302854601439873841749701061013727181154860844940165727290395467337828397137813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082P03AtanShifted.lo) = N3.frac (2477763070579069860943431957118871654565262523239812907160645784754172835227973281085355693348302854601439873841749701061013727181154860844940165727290395467337828397137813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G024082P03AtanPositive.lo = N3.frac (2477763070577432834239672572136081917389116047077185594997869914499383000637703325242241309934333652157001379565864282626551198811154148020613727685715524675239009004109931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9ede6633d1540d68
  have hBridge46 : q11EdgeS003G024082P03AtanPositive.hi = N3.frac (2477763070579069860943431957118871654565262523239812907160645784754172835227973281085355693348302854601439873841749701061013727181154860844940165727290395467337828397137813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7658994c8989f583
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2477763070577432834239672572136081917389116047077185594997869914499383000637703325242241309934333652157001379565864282626551198811154148020613727685715524675239009004109931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2477763070577432834239672572136081917389116047077185594997869914499383000637703325242241309934333652157001379565864282626551198811154148020613727685715524675239009004109931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082P03AtanShifted.hi) = q11EdgeS003G024082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2477763070579069860943431957118871654565262523239812907160645784754172835227973281085355693348302854601439873841749701061013727181154860844940165727290395467337828397137813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2477763070579069860943431957118871654565262523239812907160645784754172835227973281085355693348302854601439873841749701061013727181154860844940165727290395467337828397137813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082P03AtanShifted.lo) = q11EdgeS003G024082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G024082P03AtanValue_exact : atanI q11EdgeS003G024082P03AtanArgument = q11EdgeS003G024082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G024082P03AtanArgument q11EdgeS003G024082P03AtanMagnitude q11EdgeS003G024082P03AtanPositive q11EdgeS003G024082P03AtanValue
    q11EdgeS003G024082P03AtanMagnitude_exact q11EdgeS003G024082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P03AtanArgument = N3.frac (2204517227842938023919) (433591156212500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (433591156212500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 433591156212499999999 rfl
  have hInt7 : (0 : Int) * 433591156212500000000 ≤ (2204517227842938023919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2204517227842938023919 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G024082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082P03AtanPositive.lo = N3.frac (2477763070577432834239672572136081917389116047077185594997869914499383000637703325242241309934333652157001379565864282626551198811154148020613727685715524675239009004109931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9ede6633d1540d68
  have hBridge10 : q11EdgeS003G024082P03AtanPositive.hi = N3.frac (2477763070579069860943431957118871654565262523239812907160645784754172835227973281085355693348302854601439873841749701061013727181154860844940165727290395467337828397137813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7658994c8989f583
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1513579101788 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2477763070577432834239672572136081917389116047077185594997869914499383000637703325242241309934333652157001379565864282626551198811154148020613727685715524675239009004109931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 503180330157938303387866186432324513708155376731900916963228842661165693147382161586501509445986794219009795362778601304411808243651920548272080277648551962030907857043456 rfl
  have hInt13 : (2477763070577432834239672572136081917389116047077185594997869914499383000637703325242241309934333652157001379565864282626551198811154148020613727685715524675239009004109931 : Int) * 1099511627776 < ((1513579101788 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1296744961989055233413209617932900142195148345973297489314540440491792642534363020599984102233949152544438577275477543698154003781609401840487484239727448037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G024082P03AtanPositive.lo) = N3.frac (1513579101788) 1099511627776 := root129_rdn_cert (1513579101788 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1513579101790 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2477763070579069860943431957118871654565262523239812907160645784754172835227973281085355693348302854601439873841749701061013727181154860844940165727290395467337828397137813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 503184933774205887650584050159133502381589746956082689184410450633716517795975168251869734583097887048796269263294600077909759973870820043508262957723942237953751030693887 rfl
  have hInt17 : (2477763070579069860943431957118871654565262523239812907160645784754172835227973281085355693348302854601439873841749701061013727181154860844940165727290395467337828397137813 : Int) * 1099511627776 ≤ (1513579101790 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1296740358372787649150491754206091153521713975749115717093358832519241817885770013934615877096838059714652103374961544924656052051390502345251301559652057762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G024082P03AtanPositive.hi) = N3.frac (1513579101790) 1099511627776 := root129_rup_cert (1513579101790 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G024082P03AtanValue.lo = N3.frac (378394775447) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G024082P03AtanValue.hi = N3.frac (756789550895) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1513579101788 : Int) * 274877906944 = (378394775447 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G024082P03AtanPositive.lo) = q11EdgeS003G024082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1513579101790 : Int) * 549755813888 = (756789550895 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G024082P03AtanPositive.hi) = q11EdgeS003G024082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G024082P03 : EV := ⟨⟨((-313895987865 : Rat) / 1099511627776), ((-78473996963 : Rat) / 274877906944)⟩, ⟨((1239496121167 : Rat) / 2199023255552), ((1239496121181 : Rat) / 2199023255552)⟩, ⟨((378394775447 : Rat) / 274877906944), ((756789550895 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G024082P03AtU_exact : edge q11EdgeS003G024082P03U q11EdgeS003G024082Y = q11EdgeS003G024082P03 := by
  refine q11Edge082_exact q11EdgeS003G024082P03U q11EdgeS003G024082Y q11EdgeS003G024082P03LogArgument q11EdgeS003G024082P03AtanArgument q11EdgeS003G024082P03LogValue q11EdgeS003G024082P03AtanValue q11EdgeS003G024082P03
    q11EdgeS003G024082P03LogArgument_exact q11EdgeS003G024082P03AtanArgument_exact q11EdgeS003G024082P03LogValue_exact q11EdgeS003G024082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P03U = N3.frac (2204517227842938023919) (1278680046642236811250) := rfl
  have hBridge5 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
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
  have hInt17 : 0 < (1278680046642236811250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1278680046642236811249 rfl
  have hInt18 : (0 : Int) * 1278680046642236811250 ≤ (2204517227842938023919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2204517227842938023919 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G024082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1022944037313789449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022944037313789448 rfl
  have hInt22 : (0 : Int) * 1022944037313789449 ≤ (346872924970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346872924970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G024082P03LogValue.lo = N3.frac (1239496121167) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G024082P03LogValue.hi = N3.frac (1239496121181) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1239496121167 : Int) * (2199023255552 : Int) = (1239496121167 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P03LogValue.lo) = N3.frac (1239496121167) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1239496121181 : Int) * (2199023255552 : Int) = (1239496121181 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P03LogValue.hi) = N3.frac (1239496121181) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G024082P03AtanValue.lo = N3.frac (378394775447) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G024082P03AtanValue.hi = N3.frac (756789550895) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1239496121167 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-959527134385 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P03LogValue.lo) - (1 : Rat)) = N3.frac (-959527134385) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1278680046642236811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (562369431795318959780462067712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2204517227842938023919 : Int) * (-959527134385 : Int) * (562369431795318959780462067712000 : Int) = (-423058819666899691390030531470963 : Int) * 1278680046642236811250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P03LogValue.lo) - (1 : Rat))) = N3.frac (-423058819666899691390030531470963) (562369431795318959780462067712000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2196755592950464686642429952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (346872924970000000 : Int) * (378394775447 : Int) * (2196755592950464686642429952 : Int) = (1025428926192712728215546875 : Int) * 1022944037313789449 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G024082Y * q11EdgeS003G024082P03AtanValue.lo) = N3.frac (1025428926192712728215546875) (2196755592950464686642429952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (562369431795318959780462067712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2196755592950464686642429952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (562369431795318959780462067712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-423058819666899691390030531470963 : Int) * 2196755592950464686642429952 + (1025428926192712728215546875 : Int) * 562369431795318959780462067712000) * (562369431795318959780462067712000 : Int) = (-160549014561565232966850531470963 : Int) * 562369431795318959780462067712000 * 2196755592950464686642429952 := rfl
  have hBridge57 : ((q11EdgeS003G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P03AtanValue.lo)) = N3.frac (-160549014561565232966850531470963) (562369431795318959780462067712000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1239496121181 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-959527134371 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P03LogValue.hi) - (1 : Rat)) = N3.frac (-959527134371) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1278680046642236811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2811847158976594798902310338560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2204517227842938023919 : Int) * (-959527134371 : Int) * (2811847158976594798902310338560000 : Int) = (-2115294098303635215760351525019949 : Int) * 1278680046642236811250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2115294098303635215760351525019949) (2811847158976594798902310338560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4393511185900929373284859904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (346872924970000000 : Int) * (756789550895 : Int) * (4393511185900929373284859904 : Int) = (2050857852388135401157421875 : Int) * 1022944037313789449 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G024082Y * q11EdgeS003G024082P03AtanValue.hi) = N3.frac (2050857852388135401157421875) (4393511185900929373284859904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2811847158976594798902310338560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4393511185900929373284859904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2811847158976594798902310338560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2115294098303635215760351525019949 : Int) * 4393511185900929373284859904 + (2050857852388135401157421875 : Int) * 2811847158976594798902310338560000) * (2811847158976594798902310338560000 : Int) = (-802745072775228559019601525019949 : Int) * 2811847158976594798902310338560000 * 4393511185900929373284859904 := rfl
  have hBridge77 : ((q11EdgeS003G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P03AtanValue.hi)) = N3.frac (-802745072775228559019601525019949) (2811847158976594798902310338560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (562369431795318959780462067712000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-313895987865 : Int) * 562369431795318959780462067712000 ≤ (-160549014561565232966850531470963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51069097261858564889516506611712 rfl
  have hInt80 : (-160549014561565232966850531470963 : Int) * 1099511627776 < ((-313895987865 : Int)+1) * 562369431795318959780462067712000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 511300334533460394890945561100287 rfl
  have hBridge81 : (rdn ((q11EdgeS003G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P03AtanValue.lo))) = N3.frac (-313895987865) 1099511627776 := root129_rdn_cert (-313895987865 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2811847158976594798902310338560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-313895987852 : Int)-1) * 2811847158976594798902310338560000 < (-802745072775228559019601525019949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2354626209457624300689961649176575 rfl
  have hInt84 : (-802745072775228559019601525019949 : Int) * 1099511627776 ≤ (-313895987852 : Int) * 2811847158976594798902310338560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 457220949518970498212348689383424 rfl
  have hBridge85 : (rup ((q11EdgeS003G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P03AtanValue.hi))) = N3.frac (-313895987852) 1099511627776 := root129_rup_cert (-313895987852 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G024082P03.g.lo = N3.frac (-313895987865) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-313895987865 : Int) * 1099511627776 = (-313895987865 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P03AtanValue.lo))) = q11EdgeS003G024082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G024082P03.g.hi = N3.frac (-78473996963) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-313895987852 : Int) * 274877906944 = (-78473996963 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P03AtanValue.hi))) = q11EdgeS003G024082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G024082P03.l.lo = N3.frac (1239496121167) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1239496121167 : Int) * 2199023255552 = (1239496121167 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P03LogValue.lo) = q11EdgeS003G024082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G024082P03.l.hi = N3.frac (1239496121181) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1239496121181 : Int) * 2199023255552 = (1239496121181 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P03LogValue.hi) = q11EdgeS003G024082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G024082P03.a.lo = N3.frac (378394775447) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (378394775447 : Int) * 274877906944 = (378394775447 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G024082P03AtanValue.lo = q11EdgeS003G024082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G024082P03.a.hi = N3.frac (756789550895) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (756789550895 : Int) * 549755813888 = (756789550895 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G024082P03AtanValue.hi = q11EdgeS003G024082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G024082P03_exact : edge (q11EdgeS003G024082X - pinnedEdge 3) q11EdgeS003G024082Y = q11EdgeS003G024082P03 := by
  rw [q11EdgeS003G024082P03U_exact]
  exact q11EdgeS003G024082P03AtU_exact

end Li2Lean.P0.Q11Data
end
