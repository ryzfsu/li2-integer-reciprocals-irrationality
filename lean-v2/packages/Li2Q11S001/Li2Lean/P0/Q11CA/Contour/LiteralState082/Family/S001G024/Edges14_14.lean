/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G024.Coordinates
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
def q11EdgeS001G024082E0U : Rat := ((3007539755911613960929 : Rat) / 1253064208311491605000)
def q11EdgeS001G024082E0LogArgument : Rat := ((9065381651896756890470633478550660338543041 : Rat) / 1570169910151305226732974699985476025000000)
def q11EdgeS001G024082E0AtanArgument : Rat := ((3007539755911613960929 : Rat) / 141726033275000000000)
theorem q11EdgeS001G024082E0U_exact : q11EdgeS001G024082X = q11EdgeS001G024082E0U := by
  have hBridge1 : q11EdgeS001G024082X = N3.frac (3007539755911613960929) (1253064208311491605000) := rfl
  have hBridge2 : q11EdgeS001G024082E0U = N3.frac (3007539755911613960929) (1253064208311491605000) := rfl
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007539755911613960929 : Int) * 1253064208311491605000 = (3007539755911613960929 : Int) * 1253064208311491605000 := rfl
  have hBridge6 : q11EdgeS001G024082X = q11EdgeS001G024082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G024082E0LogArgument_exact : q11EdgeS001G024082E0U ^ 2 + q11EdgeS001G024082Y ^ 2 = q11EdgeS001G024082E0LogArgument := by
  have hBridge1 : q11EdgeS001G024082E0U = N3.frac (3007539755911613960929) (1253064208311491605000) := rfl
  have hInt2 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007539755911613960929 : Int) * (3007539755911613960929 : Int) * (1570169910151305226732974699985476025000000 : Int) = (9045295383388890483245008478550660338543041 : Int) * 1253064208311491605000 * 1253064208311491605000 := rfl
  have hBridge6 : (q11EdgeS001G024082E0U * q11EdgeS001G024082E0U) = N3.frac (9045295383388890483245008478550660338543041) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E0U ^ 2) = (q11EdgeS001G024082E0U * q11EdgeS001G024082E0U) := pow_two q11EdgeS001G024082E0U
  have hBridge8 : (q11EdgeS001G024082E0U ^ 2) = N3.frac (9045295383388890483245008478550660338543041) (1570169910151305226732974699985476025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
  have hInt10 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62806796406052209069318987999419041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28345206655000000 : Int) * (28345206655000000 : Int) * (62806796406052209069318987999419041 : Int) = (803450740314656289025000000000000 : Int) * 250612841662298321 * 250612841662298321 := rfl
  have hBridge14 : (q11EdgeS001G024082Y * q11EdgeS001G024082Y) = N3.frac (803450740314656289025000000000000) (62806796406052209069318987999419041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G024082Y ^ 2) = (q11EdgeS001G024082Y * q11EdgeS001G024082Y) := pow_two q11EdgeS001G024082Y
  have hBridge16 : (q11EdgeS001G024082Y ^ 2) = N3.frac (803450740314656289025000000000000) (62806796406052209069318987999419041) := hBridge15.trans hBridge14
  have hInt17 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62806796406052209069318987999419041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9045295383388890483245008478550660338543041 : Int) * 62806796406052209069318987999419041 + (803450740314656289025000000000000 : Int) * 1570169910151305226732974699985476025000000) * (1570169910151305226732974699985476025000000 : Int) = (9065381651896756890470633478550660338543041 : Int) * 1570169910151305226732974699985476025000000 * 62806796406052209069318987999419041 := rfl
  have hBridge21 : ((q11EdgeS001G024082E0U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = N3.frac (9065381651896756890470633478550660338543041) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G024082E0LogArgument = N3.frac (9065381651896756890470633478550660338543041) (1570169910151305226732974699985476025000000) := rfl
  have hInt23 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9065381651896756890470633478550660338543041 : Int) * 1570169910151305226732974699985476025000000 = (9065381651896756890470633478550660338543041 : Int) * 1570169910151305226732974699985476025000000 := rfl
  have hBridge26 : ((q11EdgeS001G024082E0U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = q11EdgeS001G024082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G024082E0AtanArgument_exact : q11EdgeS001G024082E0U / q11EdgeS001G024082Y = q11EdgeS001G024082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G024082E0U = N3.frac (3007539755911613960929) (1253064208311491605000) := rfl
  have hBridge2 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28345206655000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3007539755911613960929 : Int) * 250612841662298321 * (141726033275000000000 : Int) = (3007539755911613960929 : Int) * 1253064208311491605000 * (28345206655000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G024082E0U / q11EdgeS001G024082Y) = N3.frac (3007539755911613960929) (141726033275000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G024082E0AtanArgument = N3.frac (3007539755911613960929) (141726033275000000000) := rfl
  have hInt10 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3007539755911613960929 : Int) * 141726033275000000000 = (3007539755911613960929 : Int) * 141726033275000000000 := rfl
  have hBridge13 : (q11EdgeS001G024082E0U / q11EdgeS001G024082Y) = q11EdgeS001G024082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G024082E0LogK : Int := 3
def q11EdgeS001G024082E0LogDown : Rat := ((396752147333 : Rat) / 549755813888)
def q11EdgeS001G024082E0LogUp : Rat := ((793504294667 : Rat) / 1099511627776)
def q11EdgeS001G024082E0LogY : Rat := ((-153003666555 : Rat) / 946507961221)
theorem q11EdgeS001G024082E0LogK_exact : logRed q11EdgeS001G024082E0LogArgument = q11EdgeS001G024082E0LogK := by
  have hBridge1 : q11EdgeS001G024082E0LogArgument = N3.frac (9065381651896756890470633478550660338543041) (1570169910151305226732974699985476025000000) := rfl
  have hInt2 : (1570169910151305226732974699985476025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (239552901316321990912428101980737546594561 : Int) * 9065381651896756890470633478550660338543041 + (-1383059541653269677405743852791955098006475 : Int) * 1570169910151305226732974699985476025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G024082E0LogArgument.num = (9065381651896756890470633478550660338543041 : Int) ∧ q11EdgeS001G024082E0LogArgument.den = (1570169910151305226732974699985476025000000 : Nat) := N3.canonical hInt2 (239552901316321990912428101980737546594561) (-1383059541653269677405743852791955098006475) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9065381651896756890470633478550660338543041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9065381651896756890470633478550660338543041 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9065381651896756890470633478550660338543041 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1570169910151305226732974699985476025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1570169910151305226732974699985476025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1570169910151305226732974699985476025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6280679640605220906931898799941904100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9065381651896756890470633478550660338543041 : Int) * 1 * (6280679640605220906931898799941904100000000 : Int) = (9065381651896756890470633478550660338543041 : Int) * 1570169910151305226732974699985476025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G024082E0LogArgument / pow2z (2 : Int)) = N3.frac (9065381651896756890470633478550660338543041) (6280679640605220906931898799941904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6280679640605220906931898799941904100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6280679640605220906931898799941904099999999 rfl
  have hInt41 : (4 : Int) * 6280679640605220906931898799941904100000000 < (9065381651896756890470633478550660338543041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2073426393269387043684305235884364615629122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G024082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G024082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G024082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9065381651896756890470633478550660338543041 : Int) - (Nat.log2 1570169910151305226732974699985476025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G024082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G024082E0LogDown_exact : rdn (q11EdgeS001G024082E0LogArgument / pow2z q11EdgeS001G024082E0LogK) = q11EdgeS001G024082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G024082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G024082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082E0LogArgument = N3.frac (9065381651896756890470633478550660338543041) (1570169910151305226732974699985476025000000) := rfl
  have hInt10 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12561359281210441813863797599883808200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9065381651896756890470633478550660338543041 : Int) * 1 * (12561359281210441813863797599883808200000000 : Int) = (9065381651896756890470633478550660338543041 : Int) * 1570169910151305226732974699985476025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082E0LogArgument / pow2z q11EdgeS001G024082E0LogK) = N3.frac (9065381651896756890470633478550660338543041) (12561359281210441813863797599883808200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12561359281210441813863797599883808200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (793504294666 : Int) * 12561359281210441813863797599883808200000000 ≤ (9065381651896756890470633478550660338543041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4582588312483984039132820816115180947106816 rfl
  have hInt18 : (9065381651896756890470633478550660338543041 : Int) * 1099511627776 < ((793504294666 : Int)+1) * 12561359281210441813863797599883808200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7978770968726457774730976783768627252893183 rfl
  have hBridge19 : (rdn (q11EdgeS001G024082E0LogArgument / pow2z q11EdgeS001G024082E0LogK)) = N3.frac (793504294666) 1099511627776 := root129_rdn_cert (793504294666 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082E0LogDown = N3.frac (396752147333) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793504294666 : Int) * 549755813888 = (396752147333 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G024082E0LogArgument / pow2z q11EdgeS001G024082E0LogK)) = q11EdgeS001G024082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082E0LogUp_exact : rup (q11EdgeS001G024082E0LogArgument / pow2z q11EdgeS001G024082E0LogK) = q11EdgeS001G024082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G024082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G024082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082E0LogArgument = N3.frac (9065381651896756890470633478550660338543041) (1570169910151305226732974699985476025000000) := rfl
  have hInt10 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12561359281210441813863797599883808200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9065381651896756890470633478550660338543041 : Int) * 1 * (12561359281210441813863797599883808200000000 : Int) = (9065381651896756890470633478550660338543041 : Int) * 1570169910151305226732974699985476025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082E0LogArgument / pow2z q11EdgeS001G024082E0LogK) = N3.frac (9065381651896756890470633478550660338543041) (12561359281210441813863797599883808200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12561359281210441813863797599883808200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((793504294667 : Int)-1) * 12561359281210441813863797599883808200000000 < (9065381651896756890470633478550660338543041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4582588312483984039132820816115180947106815 rfl
  have hInt18 : (9065381651896756890470633478550660338543041 : Int) * 1099511627776 ≤ (793504294667 : Int) * 12561359281210441813863797599883808200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7978770968726457774730976783768627252893184 rfl
  have hBridge19 : (rup (q11EdgeS001G024082E0LogArgument / pow2z q11EdgeS001G024082E0LogK)) = N3.frac (793504294667) 1099511627776 := root129_rup_cert (793504294667 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082E0LogUp = N3.frac (793504294667) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793504294667 : Int) * 1099511627776 = (793504294667 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G024082E0LogArgument / pow2z q11EdgeS001G024082E0LogK)) = q11EdgeS001G024082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082E0LogY_exact : logCoordinate q11EdgeS001G024082E0LogDown = q11EdgeS001G024082E0LogY := by
  have hBridge1 : q11EdgeS001G024082E0LogDown = N3.frac (396752147333) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((396752147333 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-153003666555 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G024082E0LogDown - (1 : Rat)) = N3.frac (-153003666555) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((396752147333 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (946507961221 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G024082E0LogDown + (1 : Rat)) = N3.frac (946507961221) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-153003666555 : Int) * 549755813888 * (946507961221 : Int) = (-153003666555 : Int) * 549755813888 * (946507961221 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G024082E0LogDown - (1 : Rat)) / (q11EdgeS001G024082E0LogDown + (1 : Rat))) = N3.frac (-153003666555) (946507961221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G024082E0LogDown = ((q11EdgeS001G024082E0LogDown - (1 : Rat)) / (q11EdgeS001G024082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G024082E0LogDown = N3.frac (-153003666555) (946507961221) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G024082E0LogY = N3.frac (-153003666555) (946507961221) := rfl
  have hInt23 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-153003666555 : Int) * 946507961221 = (-153003666555 : Int) * 946507961221 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G024082E0LogDown = q11EdgeS001G024082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G024082E0LogH0 : Rat := ((44829078644073826398333143579091518012988577174585483013025365304247293511297107548625930630341661744070736607336063531452 : Rat) / 44435844415007613108983671283183216552956539032246347357835468263423278310570754093722845343228004809798091607775266965477)
def q11EdgeS001G024082E0LogH1 : Rat := ((50392846660222483104585654521955712569816930014194402998941140529572999245759914777073358199750477 : Rat) / 148801102753218143967556231074212170540533509627560895867920110133256846292749066426812377446633991)
def q11EdgeS001G024082E0LogH2 : Rat := ((56419973414211169856017377589582582161836406345931796185455799537147594592 : Rat) / 276825668207320006579933213268392381044776630935626286103374259683891528585)
def q11EdgeS001G024082E0LogH3 : Rat := ((9011826368791080868423349215460537748826511742791 : Rat) / 61799905372089896875378572514323322416811706800637)
def q11EdgeS001G024082E0LogH4 : Rat := ((10065341625015537068031476 : Rat) / 88691854744818669941273259)
def q11EdgeS001G024082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082E0LogP1 : Rat := ((23410121979273625568025 : Rat) / 895877320654734039810841)
def q11EdgeS001G024082E0LogP2 : Rat := ((548033811084470092289151695194427003902400625 : Rat) / 802596173663505154225695746939263927491061127281)
def q11EdgeS001G024082E0LogP3 : Rat := ((12829538366253643195921322193194907587509674393933030137676740015625 : Rat) / 719027709629402614493333021476343846869549690741886457411361713464653321)
def q11EdgeS001G024082E0LogP4 : Rat := ((300341058091768654192626231440362238493556089782714850131318370422082857862480638000390625 : Rat) / 644160617979299324534875459195723681993651556829267947480173636940505828107138815700486482452961)
def q11EdgeS001G024082E0LogP5 : Rat := ((7031020805312410163119639560954312017424021498711190052717860469358250152754450724101123782806468159937509765625 : Rat) / 577088888506592378038748977703678137051383623795407108543317769654847770267152650567829160301662400127247942958120350201)
def q11EdgeS001G024082E0LogP6 : Rat := ((164597054691174200182759250460919844254821301886388082006241215243177482191967918591619662484206365126928041209691928829998125244140625 : Rat) / 517000847214904521271650527543409810644553654835593583581640982114531890519874840843466651175922454496121591930741133404522935371300454716329041)
theorem q11EdgeS001G024082E0LogH6_exact : hsum (q11EdgeS001G024082E0LogY ^ 2) 6 0 = q11EdgeS001G024082E0LogH6 := by
  have hBridge1 : q11EdgeS001G024082E0LogY = N3.frac (-153003666555) (946507961221) := rfl
  have hInt2 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153003666555 : Int) * (-153003666555 : Int) * (895877320654734039810841 : Int) = (23410121979273625568025 : Int) * 946507961221 * 946507961221 := rfl
  have hBridge6 : (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) = N3.frac (23410121979273625568025) (895877320654734039810841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E0LogY ^ 2) = (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) := pow_two q11EdgeS001G024082E0LogY
  have hBridge8 : (q11EdgeS001G024082E0LogY ^ 2) = N3.frac (23410121979273625568025) (895877320654734039810841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G024082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G024082E0LogH5_exact : hsum (q11EdgeS001G024082E0LogY ^ 2) 5 1 = q11EdgeS001G024082E0LogH5 := by
  have hBridge1 : q11EdgeS001G024082E0LogY = N3.frac (-153003666555) (946507961221) := rfl
  have hInt2 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153003666555 : Int) * (-153003666555 : Int) * (895877320654734039810841 : Int) = (23410121979273625568025 : Int) * 946507961221 * 946507961221 := rfl
  have hBridge6 : (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) = N3.frac (23410121979273625568025) (895877320654734039810841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E0LogY ^ 2) = (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) := pow_two q11EdgeS001G024082E0LogY
  have hBridge8 : (q11EdgeS001G024082E0LogY ^ 2) = N3.frac (23410121979273625568025) (895877320654734039810841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23410121979273625568025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 895877320654734039810841 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G024082E0LogY ^ 2) * q11EdgeS001G024082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082E0LogY ^ 2) * q11EdgeS001G024082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082E0LogY ^ 2) * q11EdgeS001G024082E0LogH6)) = q11EdgeS001G024082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082E0LogY ^ 2) 5 0 q11EdgeS001G024082E0LogH6 q11EdgeS001G024082E0LogH5 q11EdgeS001G024082E0LogH6_exact hBridge32
theorem q11EdgeS001G024082E0LogH4_exact : hsum (q11EdgeS001G024082E0LogY ^ 2) 4 2 = q11EdgeS001G024082E0LogH4 := by
  have hBridge1 : q11EdgeS001G024082E0LogY = N3.frac (-153003666555) (946507961221) := rfl
  have hInt2 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153003666555 : Int) * (-153003666555 : Int) * (895877320654734039810841 : Int) = (23410121979273625568025 : Int) * 946507961221 * 946507961221 := rfl
  have hBridge6 : (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) = N3.frac (23410121979273625568025) (895877320654734039810841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E0LogY ^ 2) = (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) := pow_two q11EdgeS001G024082E0LogY
  have hBridge8 : (q11EdgeS001G024082E0LogY ^ 2) = N3.frac (23410121979273625568025) (895877320654734039810841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082E0LogH4 = N3.frac (10065341625015537068031476) (88691854744818669941273259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9854650527202074437919251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23410121979273625568025 : Int) * (1 : Int) * (9854650527202074437919251 : Int) = (23410121979273625568025 : Int) * 895877320654734039810841 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G024082E0LogY ^ 2) * q11EdgeS001G024082E0LogH5) = N3.frac (23410121979273625568025) (9854650527202074437919251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9854650527202074437919251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88691854744818669941273259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9854650527202074437919251 + (23410121979273625568025 : Int) * 9) * (88691854744818669941273259 : Int) = (10065341625015537068031476 : Int) * 9 * 9854650527202074437919251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082E0LogY ^ 2) * q11EdgeS001G024082E0LogH5)) = N3.frac (10065341625015537068031476) (88691854744818669941273259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88691854744818669941273259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88691854744818669941273259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10065341625015537068031476 : Int) * 88691854744818669941273259 = (10065341625015537068031476 : Int) * 88691854744818669941273259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082E0LogY ^ 2) * q11EdgeS001G024082E0LogH5)) = q11EdgeS001G024082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082E0LogY ^ 2) 4 1 q11EdgeS001G024082E0LogH5 q11EdgeS001G024082E0LogH4 q11EdgeS001G024082E0LogH5_exact hBridge32
theorem q11EdgeS001G024082E0LogH3_exact : hsum (q11EdgeS001G024082E0LogY ^ 2) 3 3 = q11EdgeS001G024082E0LogH3 := by
  have hBridge1 : q11EdgeS001G024082E0LogY = N3.frac (-153003666555) (946507961221) := rfl
  have hInt2 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153003666555 : Int) * (-153003666555 : Int) * (895877320654734039810841 : Int) = (23410121979273625568025 : Int) * 946507961221 * 946507961221 := rfl
  have hBridge6 : (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) = N3.frac (23410121979273625568025) (895877320654734039810841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E0LogY ^ 2) = (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) := pow_two q11EdgeS001G024082E0LogY
  have hBridge8 : (q11EdgeS001G024082E0LogY ^ 2) = N3.frac (23410121979273625568025) (895877320654734039810841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082E0LogH3 = N3.frac (9011826368791080868423349215460537748826511742791) (61799905372089896875378572514323322416811706800637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082E0LogH4 = N3.frac (10065341625015537068031476) (88691854744818669941273259) := rfl
  have hInt19 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88691854744818669941273259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8828557910298556696482653216331903202401672400091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23410121979273625568025 : Int) * (10065341625015537068031476 : Int) * (8828557910298556696482653216331903202401672400091 : Int) = (26181208356074881705813714161233506632119906100 : Int) * 895877320654734039810841 * 88691854744818669941273259 := rfl
  have hBridge23 : ((q11EdgeS001G024082E0LogY ^ 2) * q11EdgeS001G024082E0LogH4) = N3.frac (26181208356074881705813714161233506632119906100) (8828557910298556696482653216331903202401672400091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8828557910298556696482653216331903202401672400091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61799905372089896875378572514323322416811706800637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8828557910298556696482653216331903202401672400091 + (26181208356074881705813714161233506632119906100 : Int) * 7) * (61799905372089896875378572514323322416811706800637 : Int) = (9011826368791080868423349215460537748826511742791 : Int) * 7 * 8828557910298556696482653216331903202401672400091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082E0LogY ^ 2) * q11EdgeS001G024082E0LogH4)) = N3.frac (9011826368791080868423349215460537748826511742791) (61799905372089896875378572514323322416811706800637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61799905372089896875378572514323322416811706800637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61799905372089896875378572514323322416811706800637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9011826368791080868423349215460537748826511742791 : Int) * 61799905372089896875378572514323322416811706800637 = (9011826368791080868423349215460537748826511742791 : Int) * 61799905372089896875378572514323322416811706800637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082E0LogY ^ 2) * q11EdgeS001G024082E0LogH4)) = q11EdgeS001G024082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082E0LogY ^ 2) 3 2 q11EdgeS001G024082E0LogH4 q11EdgeS001G024082E0LogH3 q11EdgeS001G024082E0LogH4_exact hBridge32
theorem q11EdgeS001G024082E0LogH2_exact : hsum (q11EdgeS001G024082E0LogY ^ 2) 2 4 = q11EdgeS001G024082E0LogH2 := by
  have hBridge1 : q11EdgeS001G024082E0LogY = N3.frac (-153003666555) (946507961221) := rfl
  have hInt2 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153003666555 : Int) * (-153003666555 : Int) * (895877320654734039810841 : Int) = (23410121979273625568025 : Int) * 946507961221 * 946507961221 := rfl
  have hBridge6 : (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) = N3.frac (23410121979273625568025) (895877320654734039810841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E0LogY ^ 2) = (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) := pow_two q11EdgeS001G024082E0LogY
  have hBridge8 : (q11EdgeS001G024082E0LogY ^ 2) = N3.frac (23410121979273625568025) (895877320654734039810841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082E0LogH2 = N3.frac (56419973414211169856017377589582582161836406345931796185455799537147594592) (276825668207320006579933213268392381044776630935626286103374259683891528585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082E0LogH3 = N3.frac (9011826368791080868423349215460537748826511742791) (61799905372089896875378572514323322416811706800637) := rfl
  have hInt19 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61799905372089896875378572514323322416811706800637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55365133641464001315986642653678476208955326187125257220674851936778305717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23410121979273625568025 : Int) * (9011826368791080868423349215460537748826511742791 : Int) * (55365133641464001315986642653678476208955326187125257220674851936778305717 : Int) = (210967954549433708006146987180821190576216031761307792956189520073857775 : Int) * 895877320654734039810841 * 61799905372089896875378572514323322416811706800637 := rfl
  have hBridge23 : ((q11EdgeS001G024082E0LogY ^ 2) * q11EdgeS001G024082E0LogH3) = N3.frac (210967954549433708006146987180821190576216031761307792956189520073857775) (55365133641464001315986642653678476208955326187125257220674851936778305717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55365133641464001315986642653678476208955326187125257220674851936778305717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (276825668207320006579933213268392381044776630935626286103374259683891528585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55365133641464001315986642653678476208955326187125257220674851936778305717 + (210967954549433708006146987180821190576216031761307792956189520073857775 : Int) * 5) * (276825668207320006579933213268392381044776630935626286103374259683891528585 : Int) = (56419973414211169856017377589582582161836406345931796185455799537147594592 : Int) * 5 * 55365133641464001315986642653678476208955326187125257220674851936778305717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082E0LogY ^ 2) * q11EdgeS001G024082E0LogH3)) = N3.frac (56419973414211169856017377589582582161836406345931796185455799537147594592) (276825668207320006579933213268392381044776630935626286103374259683891528585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (276825668207320006579933213268392381044776630935626286103374259683891528585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (276825668207320006579933213268392381044776630935626286103374259683891528585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56419973414211169856017377589582582161836406345931796185455799537147594592 : Int) * 276825668207320006579933213268392381044776630935626286103374259683891528585 = (56419973414211169856017377589582582161836406345931796185455799537147594592 : Int) * 276825668207320006579933213268392381044776630935626286103374259683891528585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082E0LogY ^ 2) * q11EdgeS001G024082E0LogH3)) = q11EdgeS001G024082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082E0LogY ^ 2) 2 3 q11EdgeS001G024082E0LogH3 q11EdgeS001G024082E0LogH2 q11EdgeS001G024082E0LogH3_exact hBridge32
theorem q11EdgeS001G024082E0LogH1_exact : hsum (q11EdgeS001G024082E0LogY ^ 2) 1 5 = q11EdgeS001G024082E0LogH1 := by
  have hBridge1 : q11EdgeS001G024082E0LogY = N3.frac (-153003666555) (946507961221) := rfl
  have hInt2 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153003666555 : Int) * (-153003666555 : Int) * (895877320654734039810841 : Int) = (23410121979273625568025 : Int) * 946507961221 * 946507961221 := rfl
  have hBridge6 : (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) = N3.frac (23410121979273625568025) (895877320654734039810841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E0LogY ^ 2) = (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) := pow_two q11EdgeS001G024082E0LogY
  have hBridge8 : (q11EdgeS001G024082E0LogY ^ 2) = N3.frac (23410121979273625568025) (895877320654734039810841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082E0LogH1 = N3.frac (50392846660222483104585654521955712569816930014194402998941140529572999245759914777073358199750477) (148801102753218143967556231074212170540533509627560895867920110133256846292749066426812377446633991) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082E0LogH2 = N3.frac (56419973414211169856017377589582582161836406345931796185455799537147594592) (276825668207320006579933213268392381044776630935626286103374259683891528585) := rfl
  have hInt19 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (276825668207320006579933213268392381044776630935626286103374259683891528585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49600367584406047989185410358070723513511169875853631955973370044418948764249688808937459148877997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23410121979273625568025 : Int) * (56419973414211169856017377589582582161836406345931796185455799537147594592 : Int) * (49600367584406047989185410358070723513511169875853631955973370044418948764249688808937459148877997 : Int) = (264159691938811705133414721294996352101920046113590347655923495051350160503408656045299683624160 : Int) * 895877320654734039810841 * 276825668207320006579933213268392381044776630935626286103374259683891528585 := rfl
  have hBridge23 : ((q11EdgeS001G024082E0LogY ^ 2) * q11EdgeS001G024082E0LogH2) = N3.frac (264159691938811705133414721294996352101920046113590347655923495051350160503408656045299683624160) (49600367584406047989185410358070723513511169875853631955973370044418948764249688808937459148877997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49600367584406047989185410358070723513511169875853631955973370044418948764249688808937459148877997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (148801102753218143967556231074212170540533509627560895867920110133256846292749066426812377446633991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49600367584406047989185410358070723513511169875853631955973370044418948764249688808937459148877997 + (264159691938811705133414721294996352101920046113590347655923495051350160503408656045299683624160 : Int) * 3) * (148801102753218143967556231074212170540533509627560895867920110133256846292749066426812377446633991 : Int) = (50392846660222483104585654521955712569816930014194402998941140529572999245759914777073358199750477 : Int) * 3 * 49600367584406047989185410358070723513511169875853631955973370044418948764249688808937459148877997 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082E0LogY ^ 2) * q11EdgeS001G024082E0LogH2)) = N3.frac (50392846660222483104585654521955712569816930014194402998941140529572999245759914777073358199750477) (148801102753218143967556231074212170540533509627560895867920110133256846292749066426812377446633991) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (148801102753218143967556231074212170540533509627560895867920110133256846292749066426812377446633991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148801102753218143967556231074212170540533509627560895867920110133256846292749066426812377446633991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50392846660222483104585654521955712569816930014194402998941140529572999245759914777073358199750477 : Int) * 148801102753218143967556231074212170540533509627560895867920110133256846292749066426812377446633991 = (50392846660222483104585654521955712569816930014194402998941140529572999245759914777073358199750477 : Int) * 148801102753218143967556231074212170540533509627560895867920110133256846292749066426812377446633991 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082E0LogY ^ 2) * q11EdgeS001G024082E0LogH2)) = q11EdgeS001G024082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082E0LogY ^ 2) 1 4 q11EdgeS001G024082E0LogH2 q11EdgeS001G024082E0LogH1 q11EdgeS001G024082E0LogH2_exact hBridge32
theorem q11EdgeS001G024082E0LogH0_exact : hsum (q11EdgeS001G024082E0LogY ^ 2) 0 6 = q11EdgeS001G024082E0LogH0 := by
  have hBridge1 : q11EdgeS001G024082E0LogY = N3.frac (-153003666555) (946507961221) := rfl
  have hInt2 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153003666555 : Int) * (-153003666555 : Int) * (895877320654734039810841 : Int) = (23410121979273625568025 : Int) * 946507961221 * 946507961221 := rfl
  have hBridge6 : (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) = N3.frac (23410121979273625568025) (895877320654734039810841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E0LogY ^ 2) = (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) := pow_two q11EdgeS001G024082E0LogY
  have hBridge8 : (q11EdgeS001G024082E0LogY ^ 2) = N3.frac (23410121979273625568025) (895877320654734039810841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082E0LogH0 = N3.frac (44829078644073826398333143579091518012988577174585483013025365304247293511297107548625930630341661744070736607336063531452) (44435844415007613108983671283183216552956539032246347357835468263423278310570754093722845343228004809798091607775266965477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082E0LogH1 = N3.frac (50392846660222483104585654521955712569816930014194402998941140529572999245759914777073358199750477) (148801102753218143967556231074212170540533509627560895867920110133256846292749066426812377446633991) := rfl
  have hInt19 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (148801102753218143967556231074212170540533509627560895867920110133256846292749066426812377446633991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44435844415007613108983671283183216552956539032246347357835468263423278310570754093722845343228004809798091607775266965477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23410121979273625568025 : Int) * (50392846660222483104585654521955712569816930014194402998941140529572999245759914777073358199750477 : Int) * (44435844415007613108983671283183216552956539032246347357835468263423278310570754093722845343228004809798091607775266965477 : Int) = (393234229066213289349472295908301460032038142339135655189897040824015200726353454903085287113656934272644999560796565975 : Int) * 895877320654734039810841 * 148801102753218143967556231074212170540533509627560895867920110133256846292749066426812377446633991 := rfl
  have hBridge23 : ((q11EdgeS001G024082E0LogY ^ 2) * q11EdgeS001G024082E0LogH1) = N3.frac (393234229066213289349472295908301460032038142339135655189897040824015200726353454903085287113656934272644999560796565975) (44435844415007613108983671283183216552956539032246347357835468263423278310570754093722845343228004809798091607775266965477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44435844415007613108983671283183216552956539032246347357835468263423278310570754093722845343228004809798091607775266965477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44435844415007613108983671283183216552956539032246347357835468263423278310570754093722845343228004809798091607775266965477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44435844415007613108983671283183216552956539032246347357835468263423278310570754093722845343228004809798091607775266965477 + (393234229066213289349472295908301460032038142339135655189897040824015200726353454903085287113656934272644999560796565975 : Int) * 1) * (44435844415007613108983671283183216552956539032246347357835468263423278310570754093722845343228004809798091607775266965477 : Int) = (44829078644073826398333143579091518012988577174585483013025365304247293511297107548625930630341661744070736607336063531452 : Int) * 1 * 44435844415007613108983671283183216552956539032246347357835468263423278310570754093722845343228004809798091607775266965477 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082E0LogY ^ 2) * q11EdgeS001G024082E0LogH1)) = N3.frac (44829078644073826398333143579091518012988577174585483013025365304247293511297107548625930630341661744070736607336063531452) (44435844415007613108983671283183216552956539032246347357835468263423278310570754093722845343228004809798091607775266965477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44435844415007613108983671283183216552956539032246347357835468263423278310570754093722845343228004809798091607775266965477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44435844415007613108983671283183216552956539032246347357835468263423278310570754093722845343228004809798091607775266965477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44829078644073826398333143579091518012988577174585483013025365304247293511297107548625930630341661744070736607336063531452 : Int) * 44435844415007613108983671283183216552956539032246347357835468263423278310570754093722845343228004809798091607775266965477 = (44829078644073826398333143579091518012988577174585483013025365304247293511297107548625930630341661744070736607336063531452 : Int) * 44435844415007613108983671283183216552956539032246347357835468263423278310570754093722845343228004809798091607775266965477 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082E0LogY ^ 2) * q11EdgeS001G024082E0LogH1)) = q11EdgeS001G024082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082E0LogY ^ 2) 0 5 q11EdgeS001G024082E0LogH1 q11EdgeS001G024082E0LogH0 q11EdgeS001G024082E0LogH1_exact hBridge32
theorem q11EdgeS001G024082E0LogP0_exact : (q11EdgeS001G024082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G024082E0LogP0 := by
  have hBridge1 : q11EdgeS001G024082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G024082E0LogP1_exact : (q11EdgeS001G024082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G024082E0LogP1 := by
  have hBridge1 : q11EdgeS001G024082E0LogP1 = N3.frac (23410121979273625568025) (895877320654734039810841) := rfl
  have hBridge2 : q11EdgeS001G024082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082E0LogY = N3.frac (-153003666555) (946507961221) := rfl
  have hInt4 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153003666555 : Int) * (-153003666555 : Int) * (895877320654734039810841 : Int) = (23410121979273625568025 : Int) * 946507961221 * 946507961221 := rfl
  have hBridge8 : (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) = N3.frac (23410121979273625568025) (895877320654734039810841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082E0LogY ^ 2) = (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) := pow_two q11EdgeS001G024082E0LogY
  have hBridge10 : (q11EdgeS001G024082E0LogY ^ 2) = N3.frac (23410121979273625568025) (895877320654734039810841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23410121979273625568025 : Int) * (895877320654734039810841 : Int) = (23410121979273625568025 : Int) * 1 * 895877320654734039810841 := rfl
  have hBridge15 : (q11EdgeS001G024082E0LogP0 * (q11EdgeS001G024082E0LogY ^ 2)) = N3.frac (23410121979273625568025) (895877320654734039810841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23410121979273625568025 : Int) * 895877320654734039810841 = (23410121979273625568025 : Int) * 895877320654734039810841 := rfl
  have hBridge19 : (q11EdgeS001G024082E0LogP0 * (q11EdgeS001G024082E0LogY ^ 2)) = q11EdgeS001G024082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082E0LogY ^ 2) 0 q11EdgeS001G024082E0LogP0 q11EdgeS001G024082E0LogP1 q11EdgeS001G024082E0LogP0_exact hBridge19
theorem q11EdgeS001G024082E0LogP2_exact : (q11EdgeS001G024082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G024082E0LogP2 := by
  have hBridge1 : q11EdgeS001G024082E0LogP2 = N3.frac (548033811084470092289151695194427003902400625) (802596173663505154225695746939263927491061127281) := rfl
  have hBridge2 : q11EdgeS001G024082E0LogP1 = N3.frac (23410121979273625568025) (895877320654734039810841) := rfl
  have hBridge3 : q11EdgeS001G024082E0LogY = N3.frac (-153003666555) (946507961221) := rfl
  have hInt4 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153003666555 : Int) * (-153003666555 : Int) * (895877320654734039810841 : Int) = (23410121979273625568025 : Int) * 946507961221 * 946507961221 := rfl
  have hBridge8 : (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) = N3.frac (23410121979273625568025) (895877320654734039810841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082E0LogY ^ 2) = (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) := pow_two q11EdgeS001G024082E0LogY
  have hBridge10 : (q11EdgeS001G024082E0LogY ^ 2) = N3.frac (23410121979273625568025) (895877320654734039810841) := hBridge9.trans hBridge8
  have hInt11 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (802596173663505154225695746939263927491061127281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23410121979273625568025 : Int) * (23410121979273625568025 : Int) * (802596173663505154225695746939263927491061127281 : Int) = (548033811084470092289151695194427003902400625 : Int) * 895877320654734039810841 * 895877320654734039810841 := rfl
  have hBridge15 : (q11EdgeS001G024082E0LogP1 * (q11EdgeS001G024082E0LogY ^ 2)) = N3.frac (548033811084470092289151695194427003902400625) (802596173663505154225695746939263927491061127281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (802596173663505154225695746939263927491061127281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (802596173663505154225695746939263927491061127281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (548033811084470092289151695194427003902400625 : Int) * 802596173663505154225695746939263927491061127281 = (548033811084470092289151695194427003902400625 : Int) * 802596173663505154225695746939263927491061127281 := rfl
  have hBridge19 : (q11EdgeS001G024082E0LogP1 * (q11EdgeS001G024082E0LogY ^ 2)) = q11EdgeS001G024082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082E0LogY ^ 2) 1 q11EdgeS001G024082E0LogP1 q11EdgeS001G024082E0LogP2 q11EdgeS001G024082E0LogP1_exact hBridge19
theorem q11EdgeS001G024082E0LogP3_exact : (q11EdgeS001G024082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G024082E0LogP3 := by
  have hBridge1 : q11EdgeS001G024082E0LogP3 = N3.frac (12829538366253643195921322193194907587509674393933030137676740015625) (719027709629402614493333021476343846869549690741886457411361713464653321) := rfl
  have hBridge2 : q11EdgeS001G024082E0LogP2 = N3.frac (548033811084470092289151695194427003902400625) (802596173663505154225695746939263927491061127281) := rfl
  have hBridge3 : q11EdgeS001G024082E0LogY = N3.frac (-153003666555) (946507961221) := rfl
  have hInt4 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153003666555 : Int) * (-153003666555 : Int) * (895877320654734039810841 : Int) = (23410121979273625568025 : Int) * 946507961221 * 946507961221 := rfl
  have hBridge8 : (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) = N3.frac (23410121979273625568025) (895877320654734039810841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082E0LogY ^ 2) = (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) := pow_two q11EdgeS001G024082E0LogY
  have hBridge10 : (q11EdgeS001G024082E0LogY ^ 2) = N3.frac (23410121979273625568025) (895877320654734039810841) := hBridge9.trans hBridge8
  have hInt11 : (802596173663505154225695746939263927491061127281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (719027709629402614493333021476343846869549690741886457411361713464653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (548033811084470092289151695194427003902400625 : Int) * (23410121979273625568025 : Int) * (719027709629402614493333021476343846869549690741886457411361713464653321 : Int) = (12829538366253643195921322193194907587509674393933030137676740015625 : Int) * 802596173663505154225695746939263927491061127281 * 895877320654734039810841 := rfl
  have hBridge15 : (q11EdgeS001G024082E0LogP2 * (q11EdgeS001G024082E0LogY ^ 2)) = N3.frac (12829538366253643195921322193194907587509674393933030137676740015625) (719027709629402614493333021476343846869549690741886457411361713464653321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (719027709629402614493333021476343846869549690741886457411361713464653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (719027709629402614493333021476343846869549690741886457411361713464653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12829538366253643195921322193194907587509674393933030137676740015625 : Int) * 719027709629402614493333021476343846869549690741886457411361713464653321 = (12829538366253643195921322193194907587509674393933030137676740015625 : Int) * 719027709629402614493333021476343846869549690741886457411361713464653321 := rfl
  have hBridge19 : (q11EdgeS001G024082E0LogP2 * (q11EdgeS001G024082E0LogY ^ 2)) = q11EdgeS001G024082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082E0LogY ^ 2) 2 q11EdgeS001G024082E0LogP2 q11EdgeS001G024082E0LogP3 q11EdgeS001G024082E0LogP2_exact hBridge19
theorem q11EdgeS001G024082E0LogP4_exact : (q11EdgeS001G024082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G024082E0LogP4 := by
  have hBridge1 : q11EdgeS001G024082E0LogP4 = N3.frac (300341058091768654192626231440362238493556089782714850131318370422082857862480638000390625) (644160617979299324534875459195723681993651556829267947480173636940505828107138815700486482452961) := rfl
  have hBridge2 : q11EdgeS001G024082E0LogP3 = N3.frac (12829538366253643195921322193194907587509674393933030137676740015625) (719027709629402614493333021476343846869549690741886457411361713464653321) := rfl
  have hBridge3 : q11EdgeS001G024082E0LogY = N3.frac (-153003666555) (946507961221) := rfl
  have hInt4 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153003666555 : Int) * (-153003666555 : Int) * (895877320654734039810841 : Int) = (23410121979273625568025 : Int) * 946507961221 * 946507961221 := rfl
  have hBridge8 : (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) = N3.frac (23410121979273625568025) (895877320654734039810841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082E0LogY ^ 2) = (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) := pow_two q11EdgeS001G024082E0LogY
  have hBridge10 : (q11EdgeS001G024082E0LogY ^ 2) = N3.frac (23410121979273625568025) (895877320654734039810841) := hBridge9.trans hBridge8
  have hInt11 : (719027709629402614493333021476343846869549690741886457411361713464653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (644160617979299324534875459195723681993651556829267947480173636940505828107138815700486482452961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12829538366253643195921322193194907587509674393933030137676740015625 : Int) * (23410121979273625568025 : Int) * (644160617979299324534875459195723681993651556829267947480173636940505828107138815700486482452961 : Int) = (300341058091768654192626231440362238493556089782714850131318370422082857862480638000390625 : Int) * 719027709629402614493333021476343846869549690741886457411361713464653321 * 895877320654734039810841 := rfl
  have hBridge15 : (q11EdgeS001G024082E0LogP3 * (q11EdgeS001G024082E0LogY ^ 2)) = N3.frac (300341058091768654192626231440362238493556089782714850131318370422082857862480638000390625) (644160617979299324534875459195723681993651556829267947480173636940505828107138815700486482452961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (644160617979299324534875459195723681993651556829267947480173636940505828107138815700486482452961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (644160617979299324534875459195723681993651556829267947480173636940505828107138815700486482452961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (300341058091768654192626231440362238493556089782714850131318370422082857862480638000390625 : Int) * 644160617979299324534875459195723681993651556829267947480173636940505828107138815700486482452961 = (300341058091768654192626231440362238493556089782714850131318370422082857862480638000390625 : Int) * 644160617979299324534875459195723681993651556829267947480173636940505828107138815700486482452961 := rfl
  have hBridge19 : (q11EdgeS001G024082E0LogP3 * (q11EdgeS001G024082E0LogY ^ 2)) = q11EdgeS001G024082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082E0LogY ^ 2) 3 q11EdgeS001G024082E0LogP3 q11EdgeS001G024082E0LogP4 q11EdgeS001G024082E0LogP3_exact hBridge19
theorem q11EdgeS001G024082E0LogP5_exact : (q11EdgeS001G024082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G024082E0LogP5 := by
  have hBridge1 : q11EdgeS001G024082E0LogP5 = N3.frac (7031020805312410163119639560954312017424021498711190052717860469358250152754450724101123782806468159937509765625) (577088888506592378038748977703678137051383623795407108543317769654847770267152650567829160301662400127247942958120350201) := rfl
  have hBridge2 : q11EdgeS001G024082E0LogP4 = N3.frac (300341058091768654192626231440362238493556089782714850131318370422082857862480638000390625) (644160617979299324534875459195723681993651556829267947480173636940505828107138815700486482452961) := rfl
  have hBridge3 : q11EdgeS001G024082E0LogY = N3.frac (-153003666555) (946507961221) := rfl
  have hInt4 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153003666555 : Int) * (-153003666555 : Int) * (895877320654734039810841 : Int) = (23410121979273625568025 : Int) * 946507961221 * 946507961221 := rfl
  have hBridge8 : (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) = N3.frac (23410121979273625568025) (895877320654734039810841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082E0LogY ^ 2) = (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) := pow_two q11EdgeS001G024082E0LogY
  have hBridge10 : (q11EdgeS001G024082E0LogY ^ 2) = N3.frac (23410121979273625568025) (895877320654734039810841) := hBridge9.trans hBridge8
  have hInt11 : (644160617979299324534875459195723681993651556829267947480173636940505828107138815700486482452961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (577088888506592378038748977703678137051383623795407108543317769654847770267152650567829160301662400127247942958120350201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (300341058091768654192626231440362238493556089782714850131318370422082857862480638000390625 : Int) * (23410121979273625568025 : Int) * (577088888506592378038748977703678137051383623795407108543317769654847770267152650567829160301662400127247942958120350201 : Int) = (7031020805312410163119639560954312017424021498711190052717860469358250152754450724101123782806468159937509765625 : Int) * 644160617979299324534875459195723681993651556829267947480173636940505828107138815700486482452961 * 895877320654734039810841 := rfl
  have hBridge15 : (q11EdgeS001G024082E0LogP4 * (q11EdgeS001G024082E0LogY ^ 2)) = N3.frac (7031020805312410163119639560954312017424021498711190052717860469358250152754450724101123782806468159937509765625) (577088888506592378038748977703678137051383623795407108543317769654847770267152650567829160301662400127247942958120350201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (577088888506592378038748977703678137051383623795407108543317769654847770267152650567829160301662400127247942958120350201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (577088888506592378038748977703678137051383623795407108543317769654847770267152650567829160301662400127247942958120350201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7031020805312410163119639560954312017424021498711190052717860469358250152754450724101123782806468159937509765625 : Int) * 577088888506592378038748977703678137051383623795407108543317769654847770267152650567829160301662400127247942958120350201 = (7031020805312410163119639560954312017424021498711190052717860469358250152754450724101123782806468159937509765625 : Int) * 577088888506592378038748977703678137051383623795407108543317769654847770267152650567829160301662400127247942958120350201 := rfl
  have hBridge19 : (q11EdgeS001G024082E0LogP4 * (q11EdgeS001G024082E0LogY ^ 2)) = q11EdgeS001G024082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082E0LogY ^ 2) 4 q11EdgeS001G024082E0LogP4 q11EdgeS001G024082E0LogP5 q11EdgeS001G024082E0LogP4_exact hBridge19
theorem q11EdgeS001G024082E0LogP6_exact : (q11EdgeS001G024082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G024082E0LogP6 := by
  have hBridge1 : q11EdgeS001G024082E0LogP6 = N3.frac (164597054691174200182759250460919844254821301886388082006241215243177482191967918591619662484206365126928041209691928829998125244140625) (517000847214904521271650527543409810644553654835593583581640982114531890519874840843466651175922454496121591930741133404522935371300454716329041) := rfl
  have hBridge2 : q11EdgeS001G024082E0LogP5 = N3.frac (7031020805312410163119639560954312017424021498711190052717860469358250152754450724101123782806468159937509765625) (577088888506592378038748977703678137051383623795407108543317769654847770267152650567829160301662400127247942958120350201) := rfl
  have hBridge3 : q11EdgeS001G024082E0LogY = N3.frac (-153003666555) (946507961221) := rfl
  have hInt4 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153003666555 : Int) * (-153003666555 : Int) * (895877320654734039810841 : Int) = (23410121979273625568025 : Int) * 946507961221 * 946507961221 := rfl
  have hBridge8 : (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) = N3.frac (23410121979273625568025) (895877320654734039810841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082E0LogY ^ 2) = (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) := pow_two q11EdgeS001G024082E0LogY
  have hBridge10 : (q11EdgeS001G024082E0LogY ^ 2) = N3.frac (23410121979273625568025) (895877320654734039810841) := hBridge9.trans hBridge8
  have hInt11 : (577088888506592378038748977703678137051383623795407108543317769654847770267152650567829160301662400127247942958120350201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (517000847214904521271650527543409810644553654835593583581640982114531890519874840843466651175922454496121591930741133404522935371300454716329041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7031020805312410163119639560954312017424021498711190052717860469358250152754450724101123782806468159937509765625 : Int) * (23410121979273625568025 : Int) * (517000847214904521271650527543409810644553654835593583581640982114531890519874840843466651175922454496121591930741133404522935371300454716329041 : Int) = (164597054691174200182759250460919844254821301886388082006241215243177482191967918591619662484206365126928041209691928829998125244140625 : Int) * 577088888506592378038748977703678137051383623795407108543317769654847770267152650567829160301662400127247942958120350201 * 895877320654734039810841 := rfl
  have hBridge15 : (q11EdgeS001G024082E0LogP5 * (q11EdgeS001G024082E0LogY ^ 2)) = N3.frac (164597054691174200182759250460919844254821301886388082006241215243177482191967918591619662484206365126928041209691928829998125244140625) (517000847214904521271650527543409810644553654835593583581640982114531890519874840843466651175922454496121591930741133404522935371300454716329041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (517000847214904521271650527543409810644553654835593583581640982114531890519874840843466651175922454496121591930741133404522935371300454716329041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (517000847214904521271650527543409810644553654835593583581640982114531890519874840843466651175922454496121591930741133404522935371300454716329041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164597054691174200182759250460919844254821301886388082006241215243177482191967918591619662484206365126928041209691928829998125244140625 : Int) * 517000847214904521271650527543409810644553654835593583581640982114531890519874840843466651175922454496121591930741133404522935371300454716329041 = (164597054691174200182759250460919844254821301886388082006241215243177482191967918591619662484206365126928041209691928829998125244140625 : Int) * 517000847214904521271650527543409810644553654835593583581640982114531890519874840843466651175922454496121591930741133404522935371300454716329041 := rfl
  have hBridge19 : (q11EdgeS001G024082E0LogP5 * (q11EdgeS001G024082E0LogY ^ 2)) = q11EdgeS001G024082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082E0LogY ^ 2) 5 q11EdgeS001G024082E0LogP5 q11EdgeS001G024082E0LogP6 q11EdgeS001G024082E0LogP5_exact hBridge19
def q11EdgeS001G024082E0LogPositive : QI := ⟨((1927750766411 : Rat) / 1099511627776), ((963875383323 : Rat) / 549755813888)⟩
theorem q11EdgeS001G024082E0LogPositive_exact : logPos q11EdgeS001G024082E0LogArgument q11EdgeS001G024082E0LogK = q11EdgeS001G024082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G024082E0LogArgument q11EdgeS001G024082E0LogK q11EdgeS001G024082E0LogDown q11EdgeS001G024082E0LogUp q11EdgeS001G024082E0LogY q11EdgeS001G024082E0LogH0 q11EdgeS001G024082E0LogP6 q11EdgeS001G024082E0LogPositive
    q11EdgeS001G024082E0LogDown_exact q11EdgeS001G024082E0LogUp_exact q11EdgeS001G024082E0LogY_exact q11EdgeS001G024082E0LogH0_exact q11EdgeS001G024082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082E0LogDown = N3.frac (396752147333) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G024082E0LogUp = N3.frac (793504294667) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G024082E0LogY = N3.frac (-153003666555) (946507961221) := rfl
  have hBridge7 : q11EdgeS001G024082E0LogH0 = N3.frac (44829078644073826398333143579091518012988577174585483013025365304247293511297107548625930630341661744070736607336063531452) (44435844415007613108983671283183216552956539032246347357835468263423278310570754093722845343228004809798091607775266965477) := rfl
  have hBridge8 : q11EdgeS001G024082E0LogP6 = N3.frac (164597054691174200182759250460919844254821301886388082006241215243177482191967918591619662484206365126928041209691928829998125244140625) (517000847214904521271650527543409810644553654835593583581640982114531890519874840843466651175922454496121591930741133404522935371300454716329041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (396752147333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396752147332 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G024082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (946507961221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946507961220 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-153003666555 : Int) * 1 < (0 : Int) * 946507961221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153003666554 rfl
  have hBridge16 : q11EdgeS001G024082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G024082E0LogY) = N3.frac (153003666555) (946507961221) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-153003666555) (946507961221))
  have hInt18 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (44435844415007613108983671283183216552956539032246347357835468263423278310570754093722845343228004809798091607775266965477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42058880502382415298977687985625391242543833139231798613489029205574616519890393710118149899649832811473573572331957927042626661767417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-153003666555 : Int) * (44829078644073826398333143579091518012988577174585483013025365304247293511297107548625930630341661744070736607336063531452 : Int) * (42058880502382415298977687985625391242543833139231798613489029205574616519890393710118149899649832811473573572331957927042626661767417 : Int) = (-6859013400825743261053520907980257891888080421044161263268549714768119021663717768905935338591356579214398732202079031392577562987860 : Int) * 946507961221 * 44435844415007613108983671283183216552956539032246347357835468263423278310570754093722845343228004809798091607775266965477 := rfl
  have hBridge22 : (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogH0) = N3.frac (-6859013400825743261053520907980257891888080421044161263268549714768119021663717768905935338591356579214398732202079031392577562987860) (42058880502382415298977687985625391242543833139231798613489029205574616519890393710118149899649832811473573572331957927042626661767417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42058880502382415298977687985625391242543833139231798613489029205574616519890393710118149899649832811473573572331957927042626661767417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42058880502382415298977687985625391242543833139231798613489029205574616519890393710118149899649832811473573572331957927042626661767417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6859013400825743261053520907980257891888080421044161263268549714768119021663717768905935338591356579214398732202079031392577562987860 : Int) * (42058880502382415298977687985625391242543833139231798613489029205574616519890393710118149899649832811473573572331957927042626661767417 : Int) = (-13718026801651486522107041815960515783776160842088322526537099429536238043327435537811870677182713158428797464404158062785155125975720 : Int) * 1 * 42058880502382415298977687985625391242543833139231798613489029205574616519890393710118149899649832811473573572331957927042626661767417 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogH0)) = N3.frac (-13718026801651486522107041815960515783776160842088322526537099429536238043327435537811870677182713158428797464404158062785155125975720) (42058880502382415298977687985625391242543833139231798613489029205574616519890393710118149899649832811473573572331957927042626661767417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (517000847214904521271650527543409810644553654835593583581640982114531890519874840843466651175922454496121591930741133404522935371300454716329041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (489345417846908994473004967130721925447666143745981830739208264986805705212753513386841480002426744609118192830082715214237782218423940028982834494304119061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153003666555 : Int) * (164597054691174200182759250460919844254821301886388082006241215243177482191967918591619662484206365126928041209691928829998125244140625 : Int) * (489345417846908994473004967130721925447666143745981830739208264986805705212753513386841480002426744609118192830082715214237782218423940028982834494304119061 : Int) = (25183952871903515826181716417364309908947210924935914592608926325965110723984309915449560056115153643689078268727002712979824436129620155029296875 : Int) * 946507961221 * 517000847214904521271650527543409810644553654835593583581640982114531890519874840843466651175922454496121591930741133404522935371300454716329041 := rfl
  have hBridge32 : ((-q11EdgeS001G024082E0LogY) * q11EdgeS001G024082E0LogP6) = N3.frac (25183952871903515826181716417364309908947210924935914592608926325965110723984309915449560056115153643689078268727002712979824436129620155029296875) (489345417846908994473004967130721925447666143745981830739208264986805705212753513386841480002426744609118192830082715214237782218423940028982834494304119061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (946507961221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-153003666555 : Int) * (-153003666555 : Int) * (895877320654734039810841 : Int) = (23410121979273625568025 : Int) * 946507961221 * 946507961221 := rfl
  have hBridge37 : (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) = N3.frac (23410121979273625568025) (895877320654734039810841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G024082E0LogY ^ 2) = (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogY) := pow_two q11EdgeS001G024082E0LogY
  have hBridge39 : (q11EdgeS001G024082E0LogY ^ 2) = N3.frac (23410121979273625568025) (895877320654734039810841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 895877320654734039810841 - (23410121979273625568025 : Int) * 1) * (895877320654734039810841 : Int) = (872467198675460414242816 : Int) * 1 * 895877320654734039810841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G024082E0LogY ^ 2)) = N3.frac (872467198675460414242816) (895877320654734039810841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (489345417846908994473004967130721925447666143745981830739208264986805705212753513386841480002426744609118192830082715214237782218423940028982834494304119061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (895877320654734039810841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (476558359108305546066230117578840790023452929801082573430298857606434879465217620329621001907072443810940184384433914514783628539252767977989686935511105536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (872467198675460414242816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (25183952871903515826181716417364309908947210924935914592608926325965110723984309915449560056115153643689078268727002712979824436129620155029296875 : Int) * 895877320654734039810841 * (476558359108305546066230117578840790023452929801082573430298857606434879465217620329621001907072443810940184384433914514783628539252767977989686935511105536 : Int) = (25183952871903515826181716417364309908947210924935914592608926325965110723984309915449560056115153643689078268727002712979824436129620155029296875 : Int) * 489345417846908994473004967130721925447666143745981830739208264986805705212753513386841480002426744609118192830082715214237782218423940028982834494304119061 * (872467198675460414242816 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G024082E0LogY) * q11EdgeS001G024082E0LogP6) / ((1 : Rat) - (q11EdgeS001G024082E0LogY ^ 2))) = N3.frac (25183952871903515826181716417364309908947210924935914592608926325965110723984309915449560056115153643689078268727002712979824436129620155029296875) (476558359108305546066230117578840790023452929801082573430298857606434879465217620329621001907072443810940184384433914514783628539252767977989686935511105536) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (476558359108305546066230117578840790023452929801082573430298857606434879465217620329621001907072443810940184384433914514783628539252767977989686935511105536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (238279179554152773033115058789420395011726464900541286715149428803217439732608810164810500953536221905470092192216957257391814269626383988994843467755552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (25183952871903515826181716417364309908947210924935914592608926325965110723984309915449560056115153643689078268727002712979824436129620155029296875 : Int) * (238279179554152773033115058789420395011726464900541286715149428803217439732608810164810500953536221905470092192216957257391814269626383988994843467755552768 : Int) = (25183952871903515826181716417364309908947210924935914592608926325965110723984309915449560056115153643689078268727002712979824436129620155029296875 : Int) * 1 * 476558359108305546066230117578840790023452929801082573430298857606434879465217620329621001907072443810940184384433914514783628539252767977989686935511105536 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G024082E0LogY) * q11EdgeS001G024082E0LogP6) / ((1 : Rat) - (q11EdgeS001G024082E0LogY ^ 2)))) = N3.frac (25183952871903515826181716417364309908947210924935914592608926325965110723984309915449560056115153643689078268727002712979824436129620155029296875) (238279179554152773033115058789420395011726464900541286715149428803217439732608810164810500953536221905470092192216957257391814269626383988994843467755552768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G024082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G024082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G024082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G024082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((793504294667 : Int) * 549755813888 - (396752147333 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G024082E0LogUp - q11EdgeS001G024082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (793504294666 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (396752147333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (793504294666 : Int) = (1 : Int) * 1099511627776 * (396752147333 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G024082E0LogUp - q11EdgeS001G024082E0LogDown) / q11EdgeS001G024082E0LogDown) = N3.frac (1) (793504294666) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (42058880502382415298977687985625391242543833139231798613489029205574616519890393710118149899649832811473573572331957927042626661767417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (238279179554152773033115058789420395011726464900541286715149428803217439732608810164810500953536221905470092192216957257391814269626383988994843467755552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (18347496825669763523549859526785370415902937797341679077066506017847742859410878382690408573422289086721197098800705708819169698761231567152602947017177563136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13718026801651486522107041815960515783776160842088322526537099429536238043327435537811870677182713158428797464404158062785155125975720 : Int) * 238279179554152773033115058789420395011726464900541286715149428803217439732608810164810500953536221905470092192216957257391814269626383988994843467755552768 - (25183952871903515826181716417364309908947210924935914592608926325965110723984309915449560056115153643689078268727002712979824436129620155029296875 : Int) * 42058880502382415298977687985625391242543833139231798613489029205574616519890393710118149899649832811473573572331957927042626661767417) * (18347496825669763523549859526785370415902937797341679077066506017847742859410878382690408573422289086721197098800705708819169698761231567152602947017177563136 : Int) = (-5984264209435043513394101316139768590728004949809619195984596929484723994479430421762350155248254970643729820696339690538430270040662663107771858045756073135 : Int) * 42058880502382415298977687985625391242543833139231798613489029205574616519890393710118149899649832811473573572331957927042626661767417 * 238279179554152773033115058789420395011726464900541286715149428803217439732608810164810500953536221905470092192216957257391814269626383988994843467755552768 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082E0LogY) * q11EdgeS001G024082E0LogP6) / ((1 : Rat) - (q11EdgeS001G024082E0LogY ^ 2))))) = N3.frac (-5984264209435043513394101316139768590728004949809619195984596929484723994479430421762350155248254970643729820696339690538430270040662663107771858045756073135) (18347496825669763523549859526785370415902937797341679077066506017847742859410878382690408573422289086721197098800705708819169698761231567152602947017177563136) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G024082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (18347496825669763523549859526785370415902937797341679077066506017847742859410878382690408573422289086721197098800705708819169698761231567152602947017177563136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8748768246493226777815751803772626121474713228865470446141484269069549016671599570603565489493507903442953633690216879281601762180915626121808503635968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5984264209435043513394101316139768590728004949809619195984596929484723994479430421762350155248254970643729820696339690538430270040662663107771858045756073135 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 18347496825669763523549859526785370415902937797341679077066506017847742859410878382690408573422289086721197098800705708819169698761231567152602947017177563136) * (8748768246493226777815751803772626121474713228865470446141484269069549016671599570603565489493507903442953633690216879281601762180915626121808503635968000000000000000000000 : Int) = (15339032590723793716756576527780777022002124225933053635278572950040251257500872952707162986227133281165251493874979547594598380613734077077062465442628029670433861185385093 : Int) * 18347496825669763523549859526785370415902937797341679077066506017847742859410878382690408573422289086721197098800705708819169698761231567152602947017177563136 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082E0LogY) * q11EdgeS001G024082E0LogP6) / ((1 : Rat) - (q11EdgeS001G024082E0LogY ^ 2))))) + ((q11EdgeS001G024082E0LogK : Rat) * L2.lo)) = N3.frac (15339032590723793716756576527780777022002124225933053635278572950040251257500872952707162986227133281165251493874979547594598380613734077077062465442628029670433861185385093) (8748768246493226777815751803772626121474713228865470446141484269069549016671599570603565489493507903442953633690216879281601762180915626121808503635968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (42058880502382415298977687985625391242543833139231798613489029205574616519890393710118149899649832811473573572331957927042626661767417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (238279179554152773033115058789420395011726464900541286715149428803217439732608810164810500953536221905470092192216957257391814269626383988994843467755552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (18347496825669763523549859526785370415902937797341679077066506017847742859410878382690408573422289086721197098800705708819169698761231567152602947017177563136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13718026801651486522107041815960515783776160842088322526537099429536238043327435537811870677182713158428797464404158062785155125975720 : Int) * 238279179554152773033115058789420395011726464900541286715149428803217439732608810164810500953536221905470092192216957257391814269626383988994843467755552768 + (25183952871903515826181716417364309908947210924935914592608926325965110723984309915449560056115153643689078268727002712979824436129620155029296875 : Int) * 42058880502382415298977687985625391242543833139231798613489029205574616519890393710118149899649832811473573572331957927042626661767417) * (18347496825669763523549859526785370415902937797341679077066506017847742859410878382690408573422289086721197098800705708819169698761231567152602947017177563136 : Int) = (-5984264205556714771120959878907784262453901223831748713544466082222949340280803370268766428269022722001996159568221637154471852241769699943810354171244354385 : Int) * 42058880502382415298977687985625391242543833139231798613489029205574616519890393710118149899649832811473573572331957927042626661767417 * 238279179554152773033115058789420395011726464900541286715149428803217439732608810164810500953536221905470092192216957257391814269626383988994843467755552768 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082E0LogY) * q11EdgeS001G024082E0LogP6) / ((1 : Rat) - (q11EdgeS001G024082E0LogY ^ 2))))) = N3.frac (-5984264205556714771120959878907784262453901223831748713544466082222949340280803370268766428269022722001996159568221637154471852241769699943810354171244354385) (18347496825669763523549859526785370415902937797341679077066506017847742859410878382690408573422289086721197098800705708819169698761231567152602947017177563136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (18347496825669763523549859526785370415902937797341679077066506017847742859410878382690408573422289086721197098800705708819169698761231567152602947017177563136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (793504294666 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (18347496825669763523549859526785370415902937797341679077066506017847742859410878382690408573422289086721197098800705708819169698761231567152602947017177563136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5984264205556714771120959878907784262453901223831748713544466082222949340280803370268766428269022722001996159568221637154471852241769699943810354171244354385 : Int) * 793504294666 + (1 : Int) * 18347496825669763523549859526785370415902937797341679077066506017847742859410878382690408573422289086721197098800705708819169698761231567152602947017177563136) * (18347496825669763523549859526785370415902937797341679077066506017847742859410878382690408573422289086721197098800705708819169698761231567152602947017177563136 : Int) = (-5984264205533592657039154499862075560741011217624525600945492438753100569094533694897160594734363962563273380204746855450610649073475807398501079345849867089 : Int) * 18347496825669763523549859526785370415902937797341679077066506017847742859410878382690408573422289086721197098800705708819169698761231567152602947017177563136 * 793504294666 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082E0LogY) * q11EdgeS001G024082E0LogP6) / ((1 : Rat) - (q11EdgeS001G024082E0LogY ^ 2))))) + ((q11EdgeS001G024082E0LogUp - q11EdgeS001G024082E0LogDown) / q11EdgeS001G024082E0LogDown)) = N3.frac (-5984264205533592657039154499862075560741011217624525600945492438753100569094533694897160594734363962563273380204746855450610649073475807398501079345849867089) (18347496825669763523549859526785370415902937797341679077066506017847742859410878382690408573422289086721197098800705708819169698761231567152602947017177563136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G024082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (18347496825669763523549859526785370415902937797341679077066506017847742859410878382690408573422289086721197098800705708819169698761231567152602947017177563136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8748768246493226777815751803772626121474713228865470446141484269069549016671599570603565489493507903442953633690216879281601762180915626121808503635968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5984264205533592657039154499862075560741011217624525600945492438753100569094533694897160594734363962563273380204746855450610649073475807398501079345849867089 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 18347496825669763523549859526785370415902937797341679077066506017847742859410878382690408573422289086721197098800705708819169698761231567152602947017177563136) * (8748768246493226777815751803772626121474713228865470446141484269069549016671599570603565489493507903442953633690216879281601762180915626121808503635968000000000000000000000 : Int) = (15339032592584150455996264116832358557607384746279432775315543710444670423405917625157578020088352517171286185786610036156220624620648679755231853162826613629754792067386747 : Int) * 18347496825669763523549859526785370415902937797341679077066506017847742859410878382690408573422289086721197098800705708819169698761231567152602947017177563136 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082E0LogY) * q11EdgeS001G024082E0LogP6) / ((1 : Rat) - (q11EdgeS001G024082E0LogY ^ 2))))) + ((q11EdgeS001G024082E0LogUp - q11EdgeS001G024082E0LogDown) / q11EdgeS001G024082E0LogDown)) + ((q11EdgeS001G024082E0LogK : Rat) * L2.hi)) = N3.frac (15339032592584150455996264116832358557607384746279432775315543710444670423405917625157578020088352517171286185786610036156220624620648679755231853162826613629754792067386747) (8748768246493226777815751803772626121474713228865470446141484269069549016671599570603565489493507903442953633690216879281601762180915626121808503635968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8748768246493226777815751803772626121474713228865470446141484269069549016671599570603565489493507903442953633690216879281601762180915626121808503635968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1927750766411 : Int) * 8748768246493226777815751803772626121474713228865470446141484269069549016671599570603565489493507903442953633690216879281601762180915626121808503635968000000000000000000000 ≤ (15339032590723793716756576527780777022002124225933053635278572950040251257500872952707162986227133281165251493874979547594598380613734077077062465442628029670433861185385093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6294343470320992942520541488616561683564694364141566073195726104008261443702362621192153761069899115041517026528466677632103894559725045641301096351511532091588505835143168 rfl
  have hInt115 : (15339032590723793716756576527780777022002124225933053635278572950040251257500872952707162986227133281165251493874979547594598380613734077077062465442628029670433861185385093 : Int) * 1099511627776 < ((1927750766411 : Int)+1) * 8748768246493226777815751803772626121474713228865470446141484269069549016671599570603565489493507903442953633690216879281601762180915626121808503635968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2454424776172233835295210315156064437910018864723904372945758165061287572969236949411411728423608788401436607161750201649497867621190580480507407284456467908411494164856831 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082E0LogY) * q11EdgeS001G024082E0LogP6) / ((1 : Rat) - (q11EdgeS001G024082E0LogY ^ 2))))) + ((q11EdgeS001G024082E0LogK : Rat) * L2.lo))) = N3.frac (1927750766411) 1099511627776 := root129_rdn_cert (1927750766411 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8748768246493226777815751803772626121474713228865470446141484269069549016671599570603565489493507903442953633690216879281601762180915626121808503635968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1927750766646 : Int)-1) * 8748768246493226777815751803772626121474713228865470446141484269069549016671599570603565489493507903442953633690216879281601762180915626121808503635968000000000000000000000 < (15339032592584150455996264116832358557607384746279432775315543710444670423405917625157578020088352517171286185786610036156220624620648679755231853162826613629754792067386747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4566440396386400593443989646347745373077894419322255268467812309801659598500639627489149880587362772273866367637139316989826934323781085226921928618159213748814476499484671 rfl
  have hInt119 : (15339032592584150455996264116832358557607384746279432775315543710444670423405917625157578020088352517171286185786610036156220624620648679755231853162826613629754792067386747 : Int) * 1099511627776 ≤ (1927750766646 : Int) * 8748768246493226777815751803772626121474713228865470446141484269069549016671599570603565489493507903442953633690216879281601762180915626121808503635968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4182327850106826184371762157424880748396818809543215177673671959267889418170959943114415608906145131169087266053077562291774827857134540894886575017808786251185523500515328 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082E0LogY) * q11EdgeS001G024082E0LogP6) / ((1 : Rat) - (q11EdgeS001G024082E0LogY ^ 2))))) + ((q11EdgeS001G024082E0LogUp - q11EdgeS001G024082E0LogDown) / q11EdgeS001G024082E0LogDown)) + ((q11EdgeS001G024082E0LogK : Rat) * L2.hi))) = N3.frac (1927750766646) 1099511627776 := root129_rup_cert (1927750766646 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G024082E0LogPositive.lo = N3.frac (1927750766411) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G024082E0LogPositive.hi = N3.frac (963875383323) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1927750766411 : Int) * 1099511627776 = (1927750766411 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082E0LogY) * q11EdgeS001G024082E0LogP6) / ((1 : Rat) - (q11EdgeS001G024082E0LogY ^ 2))))) + ((q11EdgeS001G024082E0LogK : Rat) * L2.lo))) = q11EdgeS001G024082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1927750766646 : Int) * 549755813888 = (963875383323 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G024082E0LogY * q11EdgeS001G024082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082E0LogY) * q11EdgeS001G024082E0LogP6) / ((1 : Rat) - (q11EdgeS001G024082E0LogY ^ 2))))) + ((q11EdgeS001G024082E0LogUp - q11EdgeS001G024082E0LogDown) / q11EdgeS001G024082E0LogDown)) + ((q11EdgeS001G024082E0LogK : Rat) * L2.hi))) = q11EdgeS001G024082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G024082E0LogValue : QI := ⟨((1927750766411 : Rat) / 1099511627776), ((963875383323 : Rat) / 549755813888)⟩
theorem q11EdgeS001G024082E0LogValue_exact : logI q11EdgeS001G024082E0LogArgument = q11EdgeS001G024082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G024082E0LogArgument q11EdgeS001G024082E0LogK q11EdgeS001G024082E0LogPositive q11EdgeS001G024082E0LogValue q11EdgeS001G024082E0LogK_exact q11EdgeS001G024082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082E0LogArgument = N3.frac (9065381651896756890470633478550660338543041) (1570169910151305226732974699985476025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570169910151305226732974699985476025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570169910151305226732974699985476024999999 rfl
  have hInt7 : (0 : Int) * 1570169910151305226732974699985476025000000 < (9065381651896756890470633478550660338543041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9065381651896756890470633478550660338543040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G024082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082E0LogPositive.lo = N3.frac (1927750766411) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G024082E0LogPositive.hi = N3.frac (963875383323) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G024082E0LogValue.lo = N3.frac (1927750766411) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G024082E0LogValue.hi = N3.frac (963875383323) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1927750766411 : Int) * 1099511627776 = (1927750766411 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G024082E0LogPositive.lo = q11EdgeS001G024082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (963875383323 : Int) * 549755813888 = (963875383323 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G024082E0LogPositive.hi = q11EdgeS001G024082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G024082E0AtanMagnitude : Rat := ((3007539755911613960929 : Rat) / 141726033275000000000)
def q11EdgeS001G024082E0AtanReduced : Rat := ((141726033275000000000 : Rat) / 3007539755911613960929)
def q11EdgeS001G024082E0AtanRatio : Rat := ((141726033275000000000 : Rat) / 3007539755911613960929)
def q11EdgeS001G024082E0AtanDown : Rat := ((51812921587 : Rat) / 1099511627776)
def q11EdgeS001G024082E0AtanUp : Rat := ((12953230397 : Rat) / 274877906944)
def q11EdgeS001G024082E0AtanIndex : Nat := 0
theorem q11EdgeS001G024082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G024082E0AtanArgument = q11EdgeS001G024082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G024082E0AtanArgument = N3.frac (3007539755911613960929) (141726033275000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt5 : (0 : Int) * 141726033275000000000 ≤ (3007539755911613960929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007539755911613960929 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G024082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G024082E0AtanMagnitude = N3.frac (3007539755911613960929) (141726033275000000000) := rfl
  have hInt8 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007539755911613960929 : Int) * 141726033275000000000 = (3007539755911613960929 : Int) * 141726033275000000000 := rfl
  have hBridge11 : q11EdgeS001G024082E0AtanArgument = q11EdgeS001G024082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G024082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G024082E0AtanMagnitude = q11EdgeS001G024082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G024082E0AtanMagnitude = N3.frac (3007539755911613960929) (141726033275000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt5 : (1 : Int) * 141726033275000000000 < (3007539755911613960929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2865813722636613960928 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G024082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3007539755911613960929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007539755911613960929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 141726033275000000000 * (3007539755911613960929 : Int) = (141726033275000000000 : Int) * 1 * (3007539755911613960929 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G024082E0AtanMagnitude) = N3.frac (141726033275000000000) (3007539755911613960929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G024082E0AtanReduced = N3.frac (141726033275000000000) (3007539755911613960929) := rfl
  have hInt14 : (3007539755911613960929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3007539755911613960929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (141726033275000000000 : Int) * 3007539755911613960929 = (141726033275000000000 : Int) * 3007539755911613960929 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G024082E0AtanMagnitude) = q11EdgeS001G024082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G024082E0AtanIndex_exact : atIdx q11EdgeS001G024082E0AtanReduced = q11EdgeS001G024082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G024082E0AtanReduced = N3.frac (141726033275000000000) (3007539755911613960929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3007539755911613960929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3007539755911613960928 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (141726033275000000000 : Int) * 8 < (1 : Int) * 3007539755911613960929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1873731489711613960928 rfl
  have hBridge13 : q11EdgeS001G024082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G024082E0AtanIndex]
theorem q11EdgeS001G024082E0AtanRatio_exact : (q11EdgeS001G024082E0AtanReduced - (q11EdgeS001G024082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G024082E0AtanReduced * ((q11EdgeS001G024082E0AtanIndex : Rat) / 4)) = q11EdgeS001G024082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G024082E0AtanReduced = N3.frac (141726033275000000000) (3007539755911613960929) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G024082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G024082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G024082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G024082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3007539755911613960929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3007539755911613960929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((141726033275000000000 : Int) * 1 - (0 : Int) * 3007539755911613960929) * (3007539755911613960929 : Int) = (141726033275000000000 : Int) * 3007539755911613960929 * 1 := rfl
  have hBridge16 : (q11EdgeS001G024082E0AtanReduced - ((q11EdgeS001G024082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (141726033275000000000) (3007539755911613960929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3007539755911613960929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141726033275000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3007539755911613960929 * 1 := rfl
  have hBridge22 : (q11EdgeS001G024082E0AtanReduced * ((q11EdgeS001G024082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G024082E0AtanReduced * ((q11EdgeS001G024082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3007539755911613960929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3007539755911613960929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (141726033275000000000 : Int) * 1 * (3007539755911613960929 : Int) = (141726033275000000000 : Int) * 3007539755911613960929 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082E0AtanReduced - ((q11EdgeS001G024082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082E0AtanReduced * ((q11EdgeS001G024082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (141726033275000000000) (3007539755911613960929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G024082E0AtanRatio = N3.frac (141726033275000000000) (3007539755911613960929) := rfl
  have hInt35 : (3007539755911613960929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3007539755911613960929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (141726033275000000000 : Int) * 3007539755911613960929 = (141726033275000000000 : Int) * 3007539755911613960929 := rfl
  have hBridge38 : ((q11EdgeS001G024082E0AtanReduced - ((q11EdgeS001G024082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082E0AtanReduced * ((q11EdgeS001G024082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G024082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G024082E0AtanDown_exact : rdn q11EdgeS001G024082E0AtanRatio = q11EdgeS001G024082E0AtanDown := by
  have hBridge1 : q11EdgeS001G024082E0AtanRatio = N3.frac (141726033275000000000) (3007539755911613960929) := rfl
  have hInt2 : 0 < (3007539755911613960929 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (51812921587 : Int) * 3007539755911613960929 ≤ (141726033275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1597216386171241325677 rfl
  have hInt4 : (141726033275000000000 : Int) * 1099511627776 < ((51812921587 : Int)+1) * 3007539755911613960929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1410323369740372635251 rfl
  have hBridge5 : (rdn q11EdgeS001G024082E0AtanRatio) = N3.frac (51812921587) 1099511627776 := root129_rdn_cert (51812921587 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082E0AtanDown = N3.frac (51812921587) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51812921587 : Int) * 1099511627776 = (51812921587 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G024082E0AtanRatio) = q11EdgeS001G024082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G024082E0AtanUp_exact : rup q11EdgeS001G024082E0AtanRatio = q11EdgeS001G024082E0AtanUp := by
  have hBridge1 : q11EdgeS001G024082E0AtanRatio = N3.frac (141726033275000000000) (3007539755911613960929) := rfl
  have hInt2 : 0 < (3007539755911613960929 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((51812921588 : Int)-1) * 3007539755911613960929 < (141726033275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1597216386171241325676 rfl
  have hInt4 : (141726033275000000000 : Int) * 1099511627776 ≤ (51812921588 : Int) * 3007539755911613960929 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1410323369740372635252 rfl
  have hBridge5 : (rup q11EdgeS001G024082E0AtanRatio) = N3.frac (51812921588) 1099511627776 := root129_rup_cert (51812921588 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082E0AtanUp = N3.frac (12953230397) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51812921588 : Int) * 274877906944 = (12953230397 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G024082E0AtanRatio) = q11EdgeS001G024082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G024082E0AtanH0 : Rat := ((1277268801058493749106399936615878547189429526623359222359465210285942551987164534826432200442509724844086698827270402758059 : Rat) / (495 * 2 ^ 400))
def q11EdgeS001G024082E0AtanH1 : Rat := ((351969023690931185847575297050009563964718583248787921310162978999690533220759694606344368175992269 : Rat) / (495 * 2 ^ 320))
def q11EdgeS001G024082E0AtanH2 : Rat := ((174640889082097103554922544847275583318343477537453121035350144291768788859 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G024082E0AtanH3 : Rat := ((144439215970215409652697641273525025078843905378479 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G024082E0AtanH4 : Rat := ((13274022806170495426380815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G024082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082E0AtanP1 : Rat := ((2684578843380610598569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G024082E0AtanP2 : Rat := ((7206963566326776969824671379077052464847761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G024082E0AtanP3 : Rat := ((19347661915175739394415571718835420138505540037938446145669454009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G024082E0AtanP4 : Rat := ((51940323846361575787575359261870377830688399854654160337921459260203953444584906713121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G024082E0AtanP5 : Rat := ((139437894516279706636497255495852428014538016899957333531118412692332351200625788120736977814827010176123849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G024082E0AtanP6 : Rat := ((374332021583941760001629525589675844613811374112307204046633971347418251800491422176284527233456033991281170759449859280166172081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G024082E0AtanH6_exact : hsum (-q11EdgeS001G024082E0AtanDown ^ 2) 6 0 = q11EdgeS001G024082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G024082E0AtanDown = N3.frac (51812921587) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51812921587 : Int) * (51812921587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2684578843380610598569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E0AtanDown ^ 2) = (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) := pow_two q11EdgeS001G024082E0AtanDown
  have hBridge8 : (q11EdgeS001G024082E0AtanDown ^ 2) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082E0AtanDown ^ 2)) = N3.frac (-2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G024082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G024082E0AtanH5_exact : hsum (-q11EdgeS001G024082E0AtanDown ^ 2) 5 1 = q11EdgeS001G024082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G024082E0AtanDown = N3.frac (51812921587) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51812921587 : Int) * (51812921587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2684578843380610598569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E0AtanDown ^ 2) = (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) := pow_two q11EdgeS001G024082E0AtanDown
  have hBridge8 : (q11EdgeS001G024082E0AtanDown ^ 2) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082E0AtanDown ^ 2)) = N3.frac (-2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2684578843380610598569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082E0AtanDown ^ 2)) * q11EdgeS001G024082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082E0AtanDown ^ 2)) * q11EdgeS001G024082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082E0AtanDown ^ 2)) * q11EdgeS001G024082E0AtanH6)) = q11EdgeS001G024082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082E0AtanDown ^ 2) 5 0 q11EdgeS001G024082E0AtanH6 q11EdgeS001G024082E0AtanH5 q11EdgeS001G024082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7f2b15d79fe957d2 : q11EdgeS001G024082E0AtanH4 = N3.frac (13274022806170495426380815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G024082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E0AtanH4_exact : hsum (-q11EdgeS001G024082E0AtanDown ^ 2) 4 2 = q11EdgeS001G024082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G024082E0AtanDown = N3.frac (51812921587) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51812921587 : Int) * (51812921587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2684578843380610598569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E0AtanDown ^ 2) = (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) := pow_two q11EdgeS001G024082E0AtanDown
  have hBridge8 : (q11EdgeS001G024082E0AtanDown ^ 2) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082E0AtanDown ^ 2)) = N3.frac (-2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082E0AtanH4 = N3.frac (13274022806170495426380815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f2b15d79fe957d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2684578843380610598569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2684578843380610598569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082E0AtanDown ^ 2)) * q11EdgeS001G024082E0AtanH5) = N3.frac (-2684578843380610598569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2684578843380610598569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13274022806170495426380815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082E0AtanDown ^ 2)) * q11EdgeS001G024082E0AtanH5)) = N3.frac (13274022806170495426380815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13274022806170495426380815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13274022806170495426380815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082E0AtanDown ^ 2)) * q11EdgeS001G024082E0AtanH5)) = q11EdgeS001G024082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082E0AtanDown ^ 2) 4 1 q11EdgeS001G024082E0AtanH5 q11EdgeS001G024082E0AtanH4 q11EdgeS001G024082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e8ffa24c0e5a10c6 : q11EdgeS001G024082E0AtanH3 = N3.frac (144439215970215409652697641273525025078843905378479) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G024082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E0AtanH3_exact : hsum (-q11EdgeS001G024082E0AtanDown ^ 2) 3 3 = q11EdgeS001G024082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G024082E0AtanDown = N3.frac (51812921587) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51812921587 : Int) * (51812921587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2684578843380610598569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E0AtanDown ^ 2) = (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) := pow_two q11EdgeS001G024082E0AtanDown
  have hBridge8 : (q11EdgeS001G024082E0AtanDown ^ 2) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082E0AtanDown ^ 2)) = N3.frac (-2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082E0AtanH3 = N3.frac (144439215970215409652697641273525025078843905378479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e8ffa24c0e5a10c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082E0AtanH4 = N3.frac (13274022806170495426380815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f2b15d79fe957d2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2684578843380610598569 : Int) * (13274022806170495426380815 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-35635160791997035638165309340999123870488053735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082E0AtanDown ^ 2)) * q11EdgeS001G024082E0AtanH4) = N3.frac (-35635160791997035638165309340999123870488053735) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-35635160791997035638165309340999123870488053735 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144439215970215409652697641273525025078843905378479 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082E0AtanDown ^ 2)) * q11EdgeS001G024082E0AtanH4)) = N3.frac (144439215970215409652697641273525025078843905378479) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144439215970215409652697641273525025078843905378479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144439215970215409652697641273525025078843905378479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082E0AtanDown ^ 2)) * q11EdgeS001G024082E0AtanH4)) = q11EdgeS001G024082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082E0AtanDown ^ 2) 3 2 q11EdgeS001G024082E0AtanH4 q11EdgeS001G024082E0AtanH3 q11EdgeS001G024082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c5f2a2cbabe872c2 : q11EdgeS001G024082E0AtanH2 = N3.frac (174640889082097103554922544847275583318343477537453121035350144291768788859) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G024082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E0AtanH2_exact : hsum (-q11EdgeS001G024082E0AtanDown ^ 2) 2 4 = q11EdgeS001G024082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G024082E0AtanDown = N3.frac (51812921587) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51812921587 : Int) * (51812921587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2684578843380610598569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E0AtanDown ^ 2) = (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) := pow_two q11EdgeS001G024082E0AtanDown
  have hBridge8 : (q11EdgeS001G024082E0AtanDown ^ 2) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082E0AtanDown ^ 2)) = N3.frac (-2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082E0AtanH2 = N3.frac (174640889082097103554922544847275583318343477537453121035350144291768788859) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c5f2a2cbabe872c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082E0AtanH3 = N3.frac (144439215970215409652697641273525025078843905378479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e8ffa24c0e5a10c6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2684578843380610598569 : Int) * (144439215970215409652697641273525025078843905378479 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-55394066192589014764781545254669949715485650646631163737773927240113793 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082E0AtanDown ^ 2)) * q11EdgeS001G024082E0AtanH3) = N3.frac (-55394066192589014764781545254669949715485650646631163737773927240113793) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-55394066192589014764781545254669949715485650646631163737773927240113793 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174640889082097103554922544847275583318343477537453121035350144291768788859 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082E0AtanDown ^ 2)) * q11EdgeS001G024082E0AtanH3)) = N3.frac (174640889082097103554922544847275583318343477537453121035350144291768788859) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174640889082097103554922544847275583318343477537453121035350144291768788859 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174640889082097103554922544847275583318343477537453121035350144291768788859 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082E0AtanDown ^ 2)) * q11EdgeS001G024082E0AtanH3)) = q11EdgeS001G024082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082E0AtanDown ^ 2) 2 3 q11EdgeS001G024082E0AtanH3 q11EdgeS001G024082E0AtanH2 q11EdgeS001G024082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_238ab5b2aa9db68f : q11EdgeS001G024082E0AtanH1 = N3.frac (351969023690931185847575297050009563964718583248787921310162978999690533220759694606344368175992269) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G024082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E0AtanH1_exact : hsum (-q11EdgeS001G024082E0AtanDown ^ 2) 1 5 = q11EdgeS001G024082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G024082E0AtanDown = N3.frac (51812921587) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51812921587 : Int) * (51812921587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2684578843380610598569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E0AtanDown ^ 2) = (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) := pow_two q11EdgeS001G024082E0AtanDown
  have hBridge8 : (q11EdgeS001G024082E0AtanDown ^ 2) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082E0AtanDown ^ 2)) = N3.frac (-2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082E0AtanH1 = N3.frac (351969023690931185847575297050009563964718583248787921310162978999690533220759694606344368175992269) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_238ab5b2aa9db68f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082E0AtanH2 = N3.frac (174640889082097103554922544847275583318343477537453121035350144291768788859) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c5f2a2cbabe872c2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2684578843380610598569 : Int) * (174640889082097103554922544847275583318343477537453121035350144291768788859 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-468837236018977747603284467966534944727662940059785731098886290975721533045996147444376168542771 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082E0AtanDown ^ 2)) * q11EdgeS001G024082E0AtanH2) = N3.frac (-468837236018977747603284467966534944727662940059785731098886290975721533045996147444376168542771) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-468837236018977747603284467966534944727662940059785731098886290975721533045996147444376168542771 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351969023690931185847575297050009563964718583248787921310162978999690533220759694606344368175992269 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082E0AtanDown ^ 2)) * q11EdgeS001G024082E0AtanH2)) = N3.frac (351969023690931185847575297050009563964718583248787921310162978999690533220759694606344368175992269) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351969023690931185847575297050009563964718583248787921310162978999690533220759694606344368175992269 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351969023690931185847575297050009563964718583248787921310162978999690533220759694606344368175992269 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082E0AtanDown ^ 2)) * q11EdgeS001G024082E0AtanH2)) = q11EdgeS001G024082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082E0AtanDown ^ 2) 1 4 q11EdgeS001G024082E0AtanH2 q11EdgeS001G024082E0AtanH1 q11EdgeS001G024082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_632cbbc28cd022e6 : q11EdgeS001G024082E0AtanH0 = N3.frac (1277268801058493749106399936615878547189429526623359222359465210285942551987164534826432200442509724844086698827270402758059) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G024082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E0AtanH0_exact : hsum (-q11EdgeS001G024082E0AtanDown ^ 2) 0 6 = q11EdgeS001G024082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G024082E0AtanDown = N3.frac (51812921587) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51812921587 : Int) * (51812921587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2684578843380610598569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E0AtanDown ^ 2) = (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) := pow_two q11EdgeS001G024082E0AtanDown
  have hBridge8 : (q11EdgeS001G024082E0AtanDown ^ 2) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082E0AtanDown ^ 2)) = N3.frac (-2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082E0AtanH0 = N3.frac (1277268801058493749106399936615878547189429526623359222359465210285942551987164534826432200442509724844086698827270402758059) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_632cbbc28cd022e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082E0AtanH1 = N3.frac (351969023690931185847575297050009563964718583248787921310162978999690533220759694606344368175992269) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_238ab5b2aa9db68f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2684578843380610598569 : Int) * (351969023690931185847575297050009563964718583248787921310162978999690533220759694606344368175992269 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-944888594526002773280053525612330603774840827106416491711171201678020911171856515242249431158501716685371299239606463061 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082E0AtanDown ^ 2)) * q11EdgeS001G024082E0AtanH1) = N3.frac (-944888594526002773280053525612330603774840827106416491711171201678020911171856515242249431158501716685371299239606463061) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-944888594526002773280053525612330603774840827106416491711171201678020911171856515242249431158501716685371299239606463061 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277268801058493749106399936615878547189429526623359222359465210285942551987164534826432200442509724844086698827270402758059 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082E0AtanDown ^ 2)) * q11EdgeS001G024082E0AtanH1)) = N3.frac (1277268801058493749106399936615878547189429526623359222359465210285942551987164534826432200442509724844086698827270402758059) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277268801058493749106399936615878547189429526623359222359465210285942551987164534826432200442509724844086698827270402758059 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277268801058493749106399936615878547189429526623359222359465210285942551987164534826432200442509724844086698827270402758059 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082E0AtanDown ^ 2)) * q11EdgeS001G024082E0AtanH1)) = q11EdgeS001G024082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082E0AtanDown ^ 2) 0 5 q11EdgeS001G024082E0AtanH1 q11EdgeS001G024082E0AtanH0 q11EdgeS001G024082E0AtanH1_exact hBridge33
theorem q11EdgeS001G024082E0AtanP0_exact : (q11EdgeS001G024082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G024082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G024082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_715ed67d963084b5 : q11EdgeS001G024082E0AtanP1 = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G024082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E0AtanP1_exact : (q11EdgeS001G024082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G024082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G024082E0AtanP1 = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_715ed67d963084b5
  have hBridge2 : q11EdgeS001G024082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082E0AtanDown = N3.frac (51812921587) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51812921587 : Int) * (51812921587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2684578843380610598569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082E0AtanDown ^ 2) = (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) := pow_two q11EdgeS001G024082E0AtanDown
  have hBridge10 : (q11EdgeS001G024082E0AtanDown ^ 2) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2684578843380610598569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2684578843380610598569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082E0AtanP0 * (q11EdgeS001G024082E0AtanDown ^ 2)) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2684578843380610598569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2684578843380610598569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082E0AtanP0 * (q11EdgeS001G024082E0AtanDown ^ 2)) = q11EdgeS001G024082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082E0AtanDown ^ 2) 0 q11EdgeS001G024082E0AtanP0 q11EdgeS001G024082E0AtanP1 q11EdgeS001G024082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8577dce56b8a4dd1 : q11EdgeS001G024082E0AtanP2 = N3.frac (7206963566326776969824671379077052464847761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G024082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E0AtanP2_exact : (q11EdgeS001G024082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G024082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G024082E0AtanP2 = N3.frac (7206963566326776969824671379077052464847761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8577dce56b8a4dd1
  have hBridge2 : q11EdgeS001G024082E0AtanP1 = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_715ed67d963084b5
  have hBridge3 : q11EdgeS001G024082E0AtanDown = N3.frac (51812921587) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51812921587 : Int) * (51812921587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2684578843380610598569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082E0AtanDown ^ 2) = (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) := pow_two q11EdgeS001G024082E0AtanDown
  have hBridge10 : (q11EdgeS001G024082E0AtanDown ^ 2) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2684578843380610598569 : Int) * (2684578843380610598569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (7206963566326776969824671379077052464847761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082E0AtanP1 * (q11EdgeS001G024082E0AtanDown ^ 2)) = N3.frac (7206963566326776969824671379077052464847761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7206963566326776969824671379077052464847761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (7206963566326776969824671379077052464847761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082E0AtanP1 * (q11EdgeS001G024082E0AtanDown ^ 2)) = q11EdgeS001G024082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082E0AtanDown ^ 2) 1 q11EdgeS001G024082E0AtanP1 q11EdgeS001G024082E0AtanP2 q11EdgeS001G024082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_60f8498fbbab1b43 : q11EdgeS001G024082E0AtanP3 = N3.frac (19347661915175739394415571718835420138505540037938446145669454009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G024082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E0AtanP3_exact : (q11EdgeS001G024082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G024082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G024082E0AtanP3 = N3.frac (19347661915175739394415571718835420138505540037938446145669454009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_60f8498fbbab1b43
  have hBridge2 : q11EdgeS001G024082E0AtanP2 = N3.frac (7206963566326776969824671379077052464847761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8577dce56b8a4dd1
  have hBridge3 : q11EdgeS001G024082E0AtanDown = N3.frac (51812921587) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51812921587 : Int) * (51812921587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2684578843380610598569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082E0AtanDown ^ 2) = (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) := pow_two q11EdgeS001G024082E0AtanDown
  have hBridge10 : (q11EdgeS001G024082E0AtanDown ^ 2) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7206963566326776969824671379077052464847761 : Int) * (2684578843380610598569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (19347661915175739394415571718835420138505540037938446145669454009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082E0AtanP2 * (q11EdgeS001G024082E0AtanDown ^ 2)) = N3.frac (19347661915175739394415571718835420138505540037938446145669454009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19347661915175739394415571718835420138505540037938446145669454009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (19347661915175739394415571718835420138505540037938446145669454009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082E0AtanP2 * (q11EdgeS001G024082E0AtanDown ^ 2)) = q11EdgeS001G024082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082E0AtanDown ^ 2) 2 q11EdgeS001G024082E0AtanP2 q11EdgeS001G024082E0AtanP3 q11EdgeS001G024082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4f8140b42865589d : q11EdgeS001G024082E0AtanP4 = N3.frac (51940323846361575787575359261870377830688399854654160337921459260203953444584906713121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G024082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E0AtanP4_exact : (q11EdgeS001G024082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G024082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G024082E0AtanP4 = N3.frac (51940323846361575787575359261870377830688399854654160337921459260203953444584906713121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4f8140b42865589d
  have hBridge2 : q11EdgeS001G024082E0AtanP3 = N3.frac (19347661915175739394415571718835420138505540037938446145669454009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_60f8498fbbab1b43
  have hBridge3 : q11EdgeS001G024082E0AtanDown = N3.frac (51812921587) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51812921587 : Int) * (51812921587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2684578843380610598569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082E0AtanDown ^ 2) = (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) := pow_two q11EdgeS001G024082E0AtanDown
  have hBridge10 : (q11EdgeS001G024082E0AtanDown ^ 2) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19347661915175739394415571718835420138505540037938446145669454009 : Int) * (2684578843380610598569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (51940323846361575787575359261870377830688399854654160337921459260203953444584906713121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082E0AtanP3 * (q11EdgeS001G024082E0AtanDown ^ 2)) = N3.frac (51940323846361575787575359261870377830688399854654160337921459260203953444584906713121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51940323846361575787575359261870377830688399854654160337921459260203953444584906713121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (51940323846361575787575359261870377830688399854654160337921459260203953444584906713121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082E0AtanP3 * (q11EdgeS001G024082E0AtanDown ^ 2)) = q11EdgeS001G024082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082E0AtanDown ^ 2) 3 q11EdgeS001G024082E0AtanP3 q11EdgeS001G024082E0AtanP4 q11EdgeS001G024082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4b366e6e7c533c80 : q11EdgeS001G024082E0AtanP5 = N3.frac (139437894516279706636497255495852428014538016899957333531118412692332351200625788120736977814827010176123849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G024082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E0AtanP5_exact : (q11EdgeS001G024082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G024082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G024082E0AtanP5 = N3.frac (139437894516279706636497255495852428014538016899957333531118412692332351200625788120736977814827010176123849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4b366e6e7c533c80
  have hBridge2 : q11EdgeS001G024082E0AtanP4 = N3.frac (51940323846361575787575359261870377830688399854654160337921459260203953444584906713121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4f8140b42865589d
  have hBridge3 : q11EdgeS001G024082E0AtanDown = N3.frac (51812921587) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51812921587 : Int) * (51812921587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2684578843380610598569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082E0AtanDown ^ 2) = (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) := pow_two q11EdgeS001G024082E0AtanDown
  have hBridge10 : (q11EdgeS001G024082E0AtanDown ^ 2) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51940323846361575787575359261870377830688399854654160337921459260203953444584906713121 : Int) * (2684578843380610598569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (139437894516279706636497255495852428014538016899957333531118412692332351200625788120736977814827010176123849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082E0AtanP4 * (q11EdgeS001G024082E0AtanDown ^ 2)) = N3.frac (139437894516279706636497255495852428014538016899957333531118412692332351200625788120736977814827010176123849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (139437894516279706636497255495852428014538016899957333531118412692332351200625788120736977814827010176123849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (139437894516279706636497255495852428014538016899957333531118412692332351200625788120736977814827010176123849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082E0AtanP4 * (q11EdgeS001G024082E0AtanDown ^ 2)) = q11EdgeS001G024082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082E0AtanDown ^ 2) 4 q11EdgeS001G024082E0AtanP4 q11EdgeS001G024082E0AtanP5 q11EdgeS001G024082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5d8caf2b61f885c6 : q11EdgeS001G024082E0AtanP6 = N3.frac (374332021583941760001629525589675844613811374112307204046633971347418251800491422176284527233456033991281170759449859280166172081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G024082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E0AtanP6_exact : (q11EdgeS001G024082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G024082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G024082E0AtanP6 = N3.frac (374332021583941760001629525589675844613811374112307204046633971347418251800491422176284527233456033991281170759449859280166172081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5d8caf2b61f885c6
  have hBridge2 : q11EdgeS001G024082E0AtanP5 = N3.frac (139437894516279706636497255495852428014538016899957333531118412692332351200625788120736977814827010176123849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4b366e6e7c533c80
  have hBridge3 : q11EdgeS001G024082E0AtanDown = N3.frac (51812921587) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51812921587 : Int) * (51812921587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2684578843380610598569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082E0AtanDown ^ 2) = (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanDown) := pow_two q11EdgeS001G024082E0AtanDown
  have hBridge10 : (q11EdgeS001G024082E0AtanDown ^ 2) = N3.frac (2684578843380610598569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (139437894516279706636497255495852428014538016899957333531118412692332351200625788120736977814827010176123849 : Int) * (2684578843380610598569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (374332021583941760001629525589675844613811374112307204046633971347418251800491422176284527233456033991281170759449859280166172081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082E0AtanP5 * (q11EdgeS001G024082E0AtanDown ^ 2)) = N3.frac (374332021583941760001629525589675844613811374112307204046633971347418251800491422176284527233456033991281170759449859280166172081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (374332021583941760001629525589675844613811374112307204046633971347418251800491422176284527233456033991281170759449859280166172081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (374332021583941760001629525589675844613811374112307204046633971347418251800491422176284527233456033991281170759449859280166172081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082E0AtanP5 * (q11EdgeS001G024082E0AtanDown ^ 2)) = q11EdgeS001G024082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082E0AtanDown ^ 2) 5 q11EdgeS001G024082E0AtanP5 q11EdgeS001G024082E0AtanP6 q11EdgeS001G024082E0AtanP5_exact hBridge19
def q11EdgeS001G024082E0AtanSeries : QI := ⟨((1040071967350172274289320559768332756094279519115193332283759299970627051507491239588955457433388613526095883508676132287852961761912065316119022795434082783539 : Rat) / (6435 * 2 ^ 520)), ((1040071967370260745411887294790919624113810109878551190317979363175203672516901004955305398476031572332393123886028915469854576186887743199635039890553656487629 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G024082E0AtanShifted : QI := ⟨((1040071967350172274289320559768332756094279519115193332283759299970627051507491239588955457433388613526095883508676132287852961761912065316119022795434082783539 : Rat) / (6435 * 2 ^ 520)), ((1040071967370260745411887294790919624113810109878551190317979363175203672516901004955305398476031572332393123886028915469854576186887743199635039890553656487629 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G024082E0AtanPositive : QI := ⟨((641915715220397172847611957157106244645624702055426951521223713650033777354228074662808222396908759494231590619150013664665285015081204589676304323546834240746049695506906151 : Rat) / (122737884521484375 * 2 ^ 520)), ((641915715220780330029027594504898642179218870143740622088107603870592555102012559454869024227306417852706682908054088015693705822623740871017632316502328457882905482405200857 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS001G024082E0AtanValue : QI := ⟨((1675334206041 : Rat) / 1099511627776), ((1675334206043 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f4fb809ef95c85ea : q11EdgeS001G024082E0AtanSeries.lo = N3.frac (1040071967350172274289320559768332756094279519115193332283759299970627051507491239588955457433388613526095883508676132287852961761912065316119022795434082783539) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3a16dfc60d757947 : q11EdgeS001G024082E0AtanSeries.hi = N3.frac (1040071967370260745411887294790919624113810109878551190317979363175203672516901004955305398476031572332393123886028915469854576186887743199635039890553656487629) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E0AtanSeries_exact : atser q11EdgeS001G024082E0AtanRatio = q11EdgeS001G024082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G024082E0AtanRatio q11EdgeS001G024082E0AtanDown q11EdgeS001G024082E0AtanUp q11EdgeS001G024082E0AtanH0 q11EdgeS001G024082E0AtanP6 q11EdgeS001G024082E0AtanSeries
    q11EdgeS001G024082E0AtanDown_exact q11EdgeS001G024082E0AtanUp_exact q11EdgeS001G024082E0AtanH0_exact q11EdgeS001G024082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082E0AtanDown = N3.frac (51812921587) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G024082E0AtanUp = N3.frac (12953230397) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G024082E0AtanH0 = N3.frac (1277268801058493749106399936615878547189429526623359222359465210285942551987164534826432200442509724844086698827270402758059) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_632cbbc28cd022e6
  have hBridge7 : q11EdgeS001G024082E0AtanP6 = N3.frac (374332021583941760001629525589675844613811374112307204046633971347418251800491422176284527233456033991281170759449859280166172081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5d8caf2b61f885c6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (51812921587 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51812921587 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G024082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (51812921587 : Int) * (1277268801058493749106399936615878547189429526623359222359465210285942551987164534826432200442509724844086698827270402758059 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (66179028234765239222779551235740285304641391298198640270644268067800007294497627073429262256499623074831609926967046235349219499319633 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanH0) = N3.frac (66179028234765239222779551235740285304641391298198640270644268067800007294497627073429262256499623074831609926967046235349219499319633) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (51812921587 : Int) * (374332021583941760001629525589675844613811374112307204046633971347418251800491422176284527233456033991281170759449859280166172081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (19395235681831965949339203601601884473723405024089694894923455048714186615431483625285943100548423532202257942228932798141434138362801612547 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanP6) = N3.frac (19395235681831965949339203601601884473723405024089694894923455048714186615431483625285943100548423532202257942228932798141434138362801612547) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (19395235681831965949339203601601884473723405024089694894923455048714186615431483625285943100548423532202257942228932798141434138362801612547 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (19395235681831965949339203601601884473723405024089694894923455048714186615431483625285943100548423532202257942228932798141434138362801612547 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanP6) / (13 : Rat)) = N3.frac (19395235681831965949339203601601884473723405024089694894923455048714186615431483625285943100548423532202257942228932798141434138362801612547) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((66179028234765239222779551235740285304641391298198640270644268067800007294497627073429262256499623074831609926967046235349219499319633 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (19395235681831965949339203601601884473723405024089694894923455048714186615431483625285943100548423532202257942228932798141434138362801612547 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1040071967350172274289320559768332756094279519115193332283759299970627051507491239588955457433388613526095883508676132287852961761912065316119022795434082783539 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanH0) - ((q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanP6) / (13 : Rat))) = N3.frac (1040071967350172274289320559768332756094279519115193332283759299970627051507491239588955457433388613526095883508676132287852961761912065316119022795434082783539) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((66179028234765239222779551235740285304641391298198640270644268067800007294497627073429262256499623074831609926967046235349219499319633 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (19395235681831965949339203601601884473723405024089694894923455048714186615431483625285943100548423532202257942228932798141434138362801612547 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1040071967350172293490603884781979045940091084701058961269930273819424997481711737816000206710557402559179553051615429168088324568555535476138819774607679205069 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanH0) + ((q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanP6) / (13 : Rat))) = N3.frac (1040071967350172293490603884781979045940091084701058961269930273819424997481711737816000206710557402559179553051615429168088324568555535476138819774607679205069) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12953230397 : Int) * 1099511627776 - (51812921587 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G024082E0AtanUp - q11EdgeS001G024082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1040071967350172293490603884781979045940091084701058961269930273819424997481711737816000206710557402559179553051615429168088324568555535476138819774607679205069 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1040071967370260745411887294790919624113810109878551190317979363175203672516901004955305398476031572332393123886028915469854576186887743199635039890553656487629 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanH0) + ((q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G024082E0AtanUp - q11EdgeS001G024082E0AtanDown)) = N3.frac (1040071967370260745411887294790919624113810109878551190317979363175203672516901004955305398476031572332393123886028915469854576186887743199635039890553656487629) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G024082E0AtanSeries.lo = N3.frac (1040071967350172274289320559768332756094279519115193332283759299970627051507491239588955457433388613526095883508676132287852961761912065316119022795434082783539) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4fb809ef95c85ea
  have hBridge52 : q11EdgeS001G024082E0AtanSeries.hi = N3.frac (1040071967370260745411887294790919624113810109878551190317979363175203672516901004955305398476031572332393123886028915469854576186887743199635039890553656487629) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a16dfc60d757947
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1040071967350172274289320559768332756094279519115193332283759299970627051507491239588955457433388613526095883508676132287852961761912065316119022795434082783539 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1040071967350172274289320559768332756094279519115193332283759299970627051507491239588955457433388613526095883508676132287852961761912065316119022795434082783539 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanH0) - ((q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanP6) / (13 : Rat))) = q11EdgeS001G024082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1040071967370260745411887294790919624113810109878551190317979363175203672516901004955305398476031572332393123886028915469854576186887743199635039890553656487629 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1040071967370260745411887294790919624113810109878551190317979363175203672516901004955305398476031572332393123886028915469854576186887743199635039890553656487629 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanH0) + ((q11EdgeS001G024082E0AtanDown * q11EdgeS001G024082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G024082E0AtanUp - q11EdgeS001G024082E0AtanDown)) = q11EdgeS001G024082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_22d602dfbee71824 : q11EdgeS001G024082E0AtanShifted.lo = N3.frac (1040071967350172274289320559768332756094279519115193332283759299970627051507491239588955457433388613526095883508676132287852961761912065316119022795434082783539) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3af0a796ca05b454 : q11EdgeS001G024082E0AtanShifted.hi = N3.frac (1040071967370260745411887294790919624113810109878551190317979363175203672516901004955305398476031572332393123886028915469854576186887743199635039890553656487629) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E0AtanShifted_exact : atanS q11EdgeS001G024082E0AtanReduced = q11EdgeS001G024082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G024082E0AtanReduced q11EdgeS001G024082E0AtanRatio q11EdgeS001G024082E0AtanIndex q11EdgeS001G024082E0AtanSeries q11EdgeS001G024082E0AtanShifted
    q11EdgeS001G024082E0AtanIndex_exact q11EdgeS001G024082E0AtanRatio_exact q11EdgeS001G024082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082E0AtanSeries.lo = N3.frac (1040071967350172274289320559768332756094279519115193332283759299970627051507491239588955457433388613526095883508676132287852961761912065316119022795434082783539) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4fb809ef95c85ea
  have hBridge5 : q11EdgeS001G024082E0AtanSeries.hi = N3.frac (1040071967370260745411887294790919624113810109878551190317979363175203672516901004955305398476031572332393123886028915469854576186887743199635039890553656487629) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a16dfc60d757947
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1040071967350172274289320559768332756094279519115193332283759299970627051507491239588955457433388613526095883508676132287852961761912065316119022795434082783539 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1040071967350172274289320559768332756094279519115193332283759299970627051507491239588955457433388613526095883508676132287852961761912065316119022795434082783539 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G024082E0AtanSeries.lo) = N3.frac (1040071967350172274289320559768332756094279519115193332283759299970627051507491239588955457433388613526095883508676132287852961761912065316119022795434082783539) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1040071967370260745411887294790919624113810109878551190317979363175203672516901004955305398476031572332393123886028915469854576186887743199635039890553656487629 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1040071967370260745411887294790919624113810109878551190317979363175203672516901004955305398476031572332393123886028915469854576186887743199635039890553656487629 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G024082E0AtanSeries.hi) = N3.frac (1040071967370260745411887294790919624113810109878551190317979363175203672516901004955305398476031572332393123886028915469854576186887743199635039890553656487629) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G024082E0AtanShifted.lo = N3.frac (1040071967350172274289320559768332756094279519115193332283759299970627051507491239588955457433388613526095883508676132287852961761912065316119022795434082783539) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22d602dfbee71824
  have hBridge17 : q11EdgeS001G024082E0AtanShifted.hi = N3.frac (1040071967370260745411887294790919624113810109878551190317979363175203672516901004955305398476031572332393123886028915469854576186887743199635039890553656487629) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3af0a796ca05b454
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1040071967350172274289320559768332756094279519115193332283759299970627051507491239588955457433388613526095883508676132287852961761912065316119022795434082783539 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1040071967350172274289320559768332756094279519115193332283759299970627051507491239588955457433388613526095883508676132287852961761912065316119022795434082783539 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G024082E0AtanSeries.lo) = q11EdgeS001G024082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1040071967370260745411887294790919624113810109878551190317979363175203672516901004955305398476031572332393123886028915469854576186887743199635039890553656487629 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1040071967370260745411887294790919624113810109878551190317979363175203672516901004955305398476031572332393123886028915469854576186887743199635039890553656487629 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G024082E0AtanSeries.hi) = q11EdgeS001G024082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G024082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a936eb84ddecff62 : q11EdgeS001G024082E0AtanPositive.lo = N3.frac (641915715220397172847611957157106244645624702055426951521223713650033777354228074662808222396908759494231590619150013664665285015081204589676304323546834240746049695506906151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cca8aea4bebf5fdd : q11EdgeS001G024082E0AtanPositive.hi = N3.frac (641915715220780330029027594504898642179218870143740622088107603870592555102012559454869024227306417852706682908054088015693705822623740871017632316502328457882905482405200857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E0AtanPositive_exact : atanP q11EdgeS001G024082E0AtanMagnitude = q11EdgeS001G024082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G024082E0AtanMagnitude q11EdgeS001G024082E0AtanReduced q11EdgeS001G024082E0AtanShifted q11EdgeS001G024082E0AtanPositive
    q11EdgeS001G024082E0AtanReduced_exact q11EdgeS001G024082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082E0AtanMagnitude = N3.frac (3007539755911613960929) (141726033275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt7 : (1 : Int) * 141726033275000000000 < (3007539755911613960929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2865813722636613960928 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G024082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G024082E0AtanShifted.lo = N3.frac (1040071967350172274289320559768332756094279519115193332283759299970627051507491239588955457433388613526095883508676132287852961761912065316119022795434082783539) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22d602dfbee71824
  have hBridge24 : q11EdgeS001G024082E0AtanShifted.hi = N3.frac (1040071967370260745411887294790919624113810109878551190317979363175203672516901004955305398476031572332393123886028915469854576186887743199635039890553656487629) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3af0a796ca05b454
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1040071967370260745411887294790919624113810109878551190317979363175203672516901004955305398476031572332393123886028915469854576186887743199635039890553656487629 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (641915715220397172847611957157106244645624702055426951521223713650033777354228074662808222396908759494231590619150013664665285015081204589676304323546834240746049695506906151 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082E0AtanShifted.hi) = N3.frac (641915715220397172847611957157106244645624702055426951521223713650033777354228074662808222396908759494231590619150013664665285015081204589676304323546834240746049695506906151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1040071967350172274289320559768332756094279519115193332283759299970627051507491239588955457433388613526095883508676132287852961761912065316119022795434082783539 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (641915715220780330029027594504898642179218870143740622088107603870592555102012559454869024227306417852706682908054088015693705822623740871017632316502328457882905482405200857 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082E0AtanShifted.lo) = N3.frac (641915715220780330029027594504898642179218870143740622088107603870592555102012559454869024227306417852706682908054088015693705822623740871017632316502328457882905482405200857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G024082E0AtanPositive.lo = N3.frac (641915715220397172847611957157106244645624702055426951521223713650033777354228074662808222396908759494231590619150013664665285015081204589676304323546834240746049695506906151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a936eb84ddecff62
  have hBridge46 : q11EdgeS001G024082E0AtanPositive.hi = N3.frac (641915715220780330029027594504898642179218870143740622088107603870592555102012559454869024227306417852706682908054088015693705822623740871017632316502328457882905482405200857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cca8aea4bebf5fdd
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (641915715220397172847611957157106244645624702055426951521223713650033777354228074662808222396908759494231590619150013664665285015081204589676304323546834240746049695506906151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (641915715220397172847611957157106244645624702055426951521223713650033777354228074662808222396908759494231590619150013664665285015081204589676304323546834240746049695506906151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082E0AtanShifted.hi) = q11EdgeS001G024082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (641915715220780330029027594504898642179218870143740622088107603870592555102012559454869024227306417852706682908054088015693705822623740871017632316502328457882905482405200857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (641915715220780330029027594504898642179218870143740622088107603870592555102012559454869024227306417852706682908054088015693705822623740871017632316502328457882905482405200857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082E0AtanShifted.lo) = q11EdgeS001G024082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G024082E0AtanValue_exact : atanI q11EdgeS001G024082E0AtanArgument = q11EdgeS001G024082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G024082E0AtanArgument q11EdgeS001G024082E0AtanMagnitude q11EdgeS001G024082E0AtanPositive q11EdgeS001G024082E0AtanValue
    q11EdgeS001G024082E0AtanMagnitude_exact q11EdgeS001G024082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082E0AtanArgument = N3.frac (3007539755911613960929) (141726033275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt7 : (0 : Int) * 141726033275000000000 ≤ (3007539755911613960929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007539755911613960929 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G024082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082E0AtanPositive.lo = N3.frac (641915715220397172847611957157106244645624702055426951521223713650033777354228074662808222396908759494231590619150013664665285015081204589676304323546834240746049695506906151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a936eb84ddecff62
  have hBridge10 : q11EdgeS001G024082E0AtanPositive.hi = N3.frac (641915715220780330029027594504898642179218870143740622088107603870592555102012559454869024227306417852706682908054088015693705822623740871017632316502328457882905482405200857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cca8aea4bebf5fdd
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1675334206041 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (641915715220397172847611957157106244645624702055426951521223713650033777354228074662808222396908759494231590619150013664665285015081204589676304323546834240746049695506906151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 231033981513845349987072057301442986517309949149773778221946522185773142906407485495600674715200703292238629799884655982521259462108586555829326368294626148587535535676850176 rfl
  have hInt13 : (641915715220397172847611957157106244645624702055426951521223713650033777354228074662808222396908759494231590619150013664665285015081204589676304323546834240746049695506906151 : Int) * 1099511627776 < ((1675334206041 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 190251389722388108683625456680269024372971882175968660184553076888199276690874129717876186167143161733080486447332325156365001455346863530134055132458065051412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS001G024082E0AtanPositive.lo) = N3.frac (1675334206041) 1099511627776 := root129_rdn_cert (1675334206041 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1675334206043 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (641915715220780330029027594504898642179218870143740622088107603870592555102012559454869024227306417852706682908054088015693705822623740871017632316502328457882905482405200857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 231034386509983447608092995599542374189346165691958156213316304863326774665414972386413432938537685991663966370457456583437483601794574665876452674241035363696921888300204031 rfl
  have hInt17 : (641915715220780330029027594504898642179218870143740622088107603870592555102012559454869024227306417852706682908054088015693705822623740871017632316502328457882905482405200857 : Int) * 1099511627776 ≤ (1675334206043 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 190250984726250011062604518382169636700935665633784282193183294210645644931866642827063427943806179033655149876759524555448777315660875420086928826511655836303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS001G024082E0AtanPositive.hi) = N3.frac (1675334206043) 1099511627776 := root129_rup_cert (1675334206043 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G024082E0AtanValue.lo = N3.frac (1675334206041) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G024082E0AtanValue.hi = N3.frac (1675334206043) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1675334206041 : Int) * 1099511627776 = (1675334206041 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G024082E0AtanPositive.lo) = q11EdgeS001G024082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1675334206043 : Int) * 1099511627776 = (1675334206043 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G024082E0AtanPositive.hi) = q11EdgeS001G024082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G024082E0 : EV := ⟨⟨((-136060806243 : Rat) / 1099511627776), ((-17007600745 : Rat) / 137438953472)⟩, ⟨((1927750766411 : Rat) / 2199023255552), ((963875383323 : Rat) / 1099511627776)⟩, ⟨((1675334206041 : Rat) / 1099511627776), ((1675334206043 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G024082E0AtU_exact : edge q11EdgeS001G024082E0U q11EdgeS001G024082Y = q11EdgeS001G024082E0 := by
  refine q11Edge082_exact q11EdgeS001G024082E0U q11EdgeS001G024082Y q11EdgeS001G024082E0LogArgument q11EdgeS001G024082E0AtanArgument q11EdgeS001G024082E0LogValue q11EdgeS001G024082E0AtanValue q11EdgeS001G024082E0
    q11EdgeS001G024082E0LogArgument_exact q11EdgeS001G024082E0AtanArgument_exact q11EdgeS001G024082E0LogValue_exact q11EdgeS001G024082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082E0U = N3.frac (3007539755911613960929) (1253064208311491605000) := rfl
  have hBridge5 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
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
  have hInt17 : 0 < (1253064208311491605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253064208311491604999 rfl
  have hInt18 : (0 : Int) * 1253064208311491605000 ≤ (3007539755911613960929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007539755911613960929 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G024082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250612841662298321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250612841662298320 rfl
  have hInt22 : (0 : Int) * 250612841662298321 ≤ (28345206655000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28345206655000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G024082E0LogValue.lo = N3.frac (1927750766411) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G024082E0LogValue.hi = N3.frac (963875383323) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1927750766411 : Int) * (2199023255552 : Int) = (1927750766411 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E0LogValue.lo) = N3.frac (1927750766411) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (963875383323 : Int) * (1099511627776 : Int) = (963875383323 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E0LogValue.hi) = N3.frac (963875383323) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G024082E0AtanValue.lo = N3.frac (1675334206041) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G024082E0AtanValue.hi = N3.frac (1675334206043) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1927750766411 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-271272489141 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E0LogValue.lo) - (1 : Rat)) = N3.frac (-271272489141) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2755517334776825766120217640960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3007539755911613960929 : Int) * (-271272489141 : Int) * (2755517334776825766120217640960000 : Int) = (-815862795776659088771896150771989 : Int) * 1253064208311491605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E0LogValue.lo) - (1 : Rat))) = N3.frac (-815862795776659088771896150771989) (2755517334776825766120217640960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4305495835588790259562840064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28345206655000000 : Int) * (1675334206041 : Int) * (4305495835588790259562840064 : Int) = (741995223225351475044609375 : Int) * 250612841662298321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G024082Y * q11EdgeS001G024082E0AtanValue.lo) = N3.frac (741995223225351475044609375) (4305495835588790259562840064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2755517334776825766120217640960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4305495835588790259562840064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2755517334776825766120217640960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-815862795776659088771896150771989 : Int) * 4305495835588790259562840064 + (741995223225351475044609375 : Int) * 2755517334776825766120217640960000) * (2755517334776825766120217640960000 : Int) = (-340985852912434144743346150771989 : Int) * 2755517334776825766120217640960000 * 4305495835588790259562840064 := rfl
  have hBridge57 : ((q11EdgeS001G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082E0AtanValue.lo)) = N3.frac (-340985852912434144743346150771989) (2755517334776825766120217640960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((963875383323 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-135636244453 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E0LogValue.hi) - (1 : Rat)) = N3.frac (-135636244453) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1377758667388412883060108820480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3007539755911613960929 : Int) * (-135636244453 : Int) * (1377758667388412883060108820480000 : Int) = (-407931397534943623066333434976837 : Int) * 1253064208311491605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E0LogValue.hi) - (1 : Rat))) = N3.frac (-407931397534943623066333434976837) (1377758667388412883060108820480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4305495835588790259562840064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28345206655000000 : Int) * (1675334206043 : Int) * (4305495835588790259562840064 : Int) = (741995223226237262752578125 : Int) * 250612841662298321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G024082Y * q11EdgeS001G024082E0AtanValue.hi) = N3.frac (741995223226237262752578125) (4305495835588790259562840064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1377758667388412883060108820480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4305495835588790259562840064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1377758667388412883060108820480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-407931397534943623066333434976837 : Int) * 4305495835588790259562840064 + (741995223226237262752578125 : Int) * 1377758667388412883060108820480000) * (1377758667388412883060108820480000 : Int) = (-170492926102547698985508434976837 : Int) * 1377758667388412883060108820480000 * 4305495835588790259562840064 := rfl
  have hBridge77 : ((q11EdgeS001G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082E0AtanValue.hi)) = N3.frac (-170492926102547698985508434976837) (1377758667388412883060108820480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2755517334776825766120217640960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-136060806243 : Int) * 2755517334776825766120217640960000 ≤ (-340985852912434144743346150771989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1959279333494046311315556098113536 rfl
  have hInt80 : (-340985852912434144743346150771989 : Int) * 1099511627776 < ((-136060806243 : Int)+1) * 2755517334776825766120217640960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 796238001282779454804661542846463 rfl
  have hBridge81 : (rdn ((q11EdgeS001G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082E0AtanValue.lo))) = N3.frac (-136060806243) 1099511627776 := root129_rdn_cert (-136060806243 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1377758667388412883060108820480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-136060805960 : Int)-1) * 1377758667388412883060108820480000 < (-170492926102547698985508434976837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1315283889554406946513560155455487 rfl
  have hInt84 : (-170492926102547698985508434976837 : Int) * 1099511627776 ≤ (-136060805960 : Int) * 1377758667388412883060108820480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62474777834005936546548665024512 rfl
  have hBridge85 : (rup ((q11EdgeS001G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082E0AtanValue.hi))) = N3.frac (-136060805960) 1099511627776 := root129_rup_cert (-136060805960 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G024082E0.g.lo = N3.frac (-136060806243) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-136060806243 : Int) * 1099511627776 = (-136060806243 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082E0AtanValue.lo))) = q11EdgeS001G024082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G024082E0.g.hi = N3.frac (-17007600745) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-136060805960 : Int) * 137438953472 = (-17007600745 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082E0AtanValue.hi))) = q11EdgeS001G024082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G024082E0.l.lo = N3.frac (1927750766411) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1927750766411 : Int) * 2199023255552 = (1927750766411 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E0LogValue.lo) = q11EdgeS001G024082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G024082E0.l.hi = N3.frac (963875383323) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (963875383323 : Int) * 1099511627776 = (963875383323 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E0LogValue.hi) = q11EdgeS001G024082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G024082E0.a.lo = N3.frac (1675334206041) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1675334206041 : Int) * 1099511627776 = (1675334206041 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G024082E0AtanValue.lo = q11EdgeS001G024082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G024082E0.a.hi = N3.frac (1675334206043) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1675334206043 : Int) * 1099511627776 = (1675334206043 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G024082E0AtanValue.hi = q11EdgeS001G024082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G024082E0_exact : edge (q11EdgeS001G024082X) q11EdgeS001G024082Y = q11EdgeS001G024082E0 := by
  rw [q11EdgeS001G024082E0U_exact]
  exact q11EdgeS001G024082E0AtU_exact

end Li2Lean.P0.Q11Data
end
