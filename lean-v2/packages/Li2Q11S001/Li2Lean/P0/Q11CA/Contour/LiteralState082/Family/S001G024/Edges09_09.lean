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
def q11EdgeS001G024082F00U : Rat := ((3634071860067359763429 : Rat) / 1253064208311491605000)
def q11EdgeS001G024082F00LogArgument : Rat := ((13226564552641306448777334353609210845838041 : Rat) / 1570169910151305226732974699985476025000000)
def q11EdgeS001G024082F00AtanArgument : Rat := ((3634071860067359763429 : Rat) / 141726033275000000000)
theorem q11EdgeS001G024082F00U_exact : q11EdgeS001G024082X + frequencyEdge 0 = q11EdgeS001G024082F00U := by
  have hBridge1 : q11EdgeS001G024082X = N3.frac (3007539755911613960929) (1253064208311491605000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007539755911613960929 : Int) * 2 + (1 : Int) * 1253064208311491605000) * (1253064208311491605000 : Int) = (3634071860067359763429 : Int) * 1253064208311491605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G024082X + frequencyEdge 0) = N3.frac (3634071860067359763429) (1253064208311491605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G024082F00U = N3.frac (3634071860067359763429) (1253064208311491605000) := rfl
  have hInt9 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3634071860067359763429 : Int) * 1253064208311491605000 = (3634071860067359763429 : Int) * 1253064208311491605000 := rfl
  have hBridge12 : (q11EdgeS001G024082X + frequencyEdge 0) = q11EdgeS001G024082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G024082F00LogArgument_exact : q11EdgeS001G024082F00U ^ 2 + q11EdgeS001G024082Y ^ 2 = q11EdgeS001G024082F00LogArgument := by
  have hBridge1 : q11EdgeS001G024082F00U = N3.frac (3634071860067359763429) (1253064208311491605000) := rfl
  have hInt2 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3634071860067359763429 : Int) * (3634071860067359763429 : Int) * (1570169910151305226732974699985476025000000 : Int) = (13206478284133440041551709353609210845838041 : Int) * 1253064208311491605000 * 1253064208311491605000 := rfl
  have hBridge6 : (q11EdgeS001G024082F00U * q11EdgeS001G024082F00U) = N3.frac (13206478284133440041551709353609210845838041) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F00U ^ 2) = (q11EdgeS001G024082F00U * q11EdgeS001G024082F00U) := pow_two q11EdgeS001G024082F00U
  have hBridge8 : (q11EdgeS001G024082F00U ^ 2) = N3.frac (13206478284133440041551709353609210845838041) (1570169910151305226732974699985476025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13206478284133440041551709353609210845838041 : Int) * 62806796406052209069318987999419041 + (803450740314656289025000000000000 : Int) * 1570169910151305226732974699985476025000000) * (1570169910151305226732974699985476025000000 : Int) = (13226564552641306448777334353609210845838041 : Int) * 1570169910151305226732974699985476025000000 * 62806796406052209069318987999419041 := rfl
  have hBridge21 : ((q11EdgeS001G024082F00U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = N3.frac (13226564552641306448777334353609210845838041) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G024082F00LogArgument = N3.frac (13226564552641306448777334353609210845838041) (1570169910151305226732974699985476025000000) := rfl
  have hInt23 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13226564552641306448777334353609210845838041 : Int) * 1570169910151305226732974699985476025000000 = (13226564552641306448777334353609210845838041 : Int) * 1570169910151305226732974699985476025000000 := rfl
  have hBridge26 : ((q11EdgeS001G024082F00U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = q11EdgeS001G024082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G024082F00AtanArgument_exact : q11EdgeS001G024082F00U / q11EdgeS001G024082Y = q11EdgeS001G024082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G024082F00U = N3.frac (3634071860067359763429) (1253064208311491605000) := rfl
  have hBridge2 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28345206655000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3634071860067359763429 : Int) * 250612841662298321 * (141726033275000000000 : Int) = (3634071860067359763429 : Int) * 1253064208311491605000 * (28345206655000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G024082F00U / q11EdgeS001G024082Y) = N3.frac (3634071860067359763429) (141726033275000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G024082F00AtanArgument = N3.frac (3634071860067359763429) (141726033275000000000) := rfl
  have hInt10 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3634071860067359763429 : Int) * 141726033275000000000 = (3634071860067359763429 : Int) * 141726033275000000000 := rfl
  have hBridge13 : (q11EdgeS001G024082F00U / q11EdgeS001G024082Y) = q11EdgeS001G024082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G024082F00LogK : Int := 3
def q11EdgeS001G024082F00LogDown : Rat := ((578868942269 : Rat) / 549755813888)
def q11EdgeS001G024082F00LogUp : Rat := ((1157737884539 : Rat) / 1099511627776)
def q11EdgeS001G024082F00LogY : Rat := ((29113128381 : Rat) / 1128624756157)
theorem q11EdgeS001G024082F00LogK_exact : logRed q11EdgeS001G024082F00LogArgument = q11EdgeS001G024082F00LogK := by
  have hBridge1 : q11EdgeS001G024082F00LogArgument = N3.frac (13226564552641306448777334353609210845838041) (1570169910151305226732974699985476025000000) := rfl
  have hInt2 : (1570169910151305226732974699985476025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (501266512190986479228612592351372921899561 : Int) * 13226564552641306448777334353609210845838041 + (-4222494545786167544295717929108763264504347 : Int) * 1570169910151305226732974699985476025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G024082F00LogArgument.num = (13226564552641306448777334353609210845838041 : Int) ∧ q11EdgeS001G024082F00LogArgument.den = (1570169910151305226732974699985476025000000 : Nat) := N3.canonical hInt2 (501266512190986479228612592351372921899561) (-4222494545786167544295717929108763264504347) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13226564552641306448777334353609210845838041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13226564552641306448777334353609210845838041 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13226564552641306448777334353609210845838041 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1570169910151305226732974699985476025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1570169910151305226732974699985476025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1570169910151305226732974699985476025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12561359281210441813863797599883808200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13226564552641306448777334353609210845838041 : Int) * 1 * (12561359281210441813863797599883808200000000 : Int) = (13226564552641306448777334353609210845838041 : Int) * 1570169910151305226732974699985476025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G024082F00LogArgument / pow2z (3 : Int)) = N3.frac (13226564552641306448777334353609210845838041) (12561359281210441813863797599883808200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12561359281210441813863797599883808200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12561359281210441813863797599883808199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13226564552641306448777334353609210845838041 : Int) * 3 ≤ (4 : Int) * 12561359281210441813863797599883808200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10565743466917847909123187338707600262485877 rfl
  have hBridge42 : (q11EdgeS001G024082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12561359281210441813863797599883808200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12561359281210441813863797599883808199999999 rfl
  have hInt45 : (2 : Int) * 12561359281210441813863797599883808200000000 ≤ (13226564552641306448777334353609210845838041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14556975095503035718604407861060016137514123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G024082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G024082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G024082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13226564552641306448777334353609210845838041 : Int) - (Nat.log2 1570169910151305226732974699985476025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G024082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G024082F00LogDown_exact : rdn (q11EdgeS001G024082F00LogArgument / pow2z q11EdgeS001G024082F00LogK) = q11EdgeS001G024082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G024082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G024082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F00LogArgument = N3.frac (13226564552641306448777334353609210845838041) (1570169910151305226732974699985476025000000) := rfl
  have hInt10 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12561359281210441813863797599883808200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13226564552641306448777334353609210845838041 : Int) * 1 * (12561359281210441813863797599883808200000000 : Int) = (13226564552641306448777334353609210845838041 : Int) * 1570169910151305226732974699985476025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F00LogArgument / pow2z q11EdgeS001G024082F00LogK) = N3.frac (13226564552641306448777334353609210845838041) (12561359281210441813863797599883808200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12561359281210441813863797599883808200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1157737884538 : Int) * 12561359281210441813863797599883808200000000 ≤ (13226564552641306448777334353609210845838041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8634936171400266758586337626840643173026816 rfl
  have hInt18 : (13226564552641306448777334353609210845838041 : Int) * 1099511627776 < ((1157737884538 : Int)+1) * 12561359281210441813863797599883808200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3926423109810175055277459973043165026973183 rfl
  have hBridge19 : (rdn (q11EdgeS001G024082F00LogArgument / pow2z q11EdgeS001G024082F00LogK)) = N3.frac (1157737884538) 1099511627776 := root129_rdn_cert (1157737884538 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082F00LogDown = N3.frac (578868942269) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1157737884538 : Int) * 549755813888 = (578868942269 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G024082F00LogArgument / pow2z q11EdgeS001G024082F00LogK)) = q11EdgeS001G024082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082F00LogUp_exact : rup (q11EdgeS001G024082F00LogArgument / pow2z q11EdgeS001G024082F00LogK) = q11EdgeS001G024082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G024082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G024082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F00LogArgument = N3.frac (13226564552641306448777334353609210845838041) (1570169910151305226732974699985476025000000) := rfl
  have hInt10 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12561359281210441813863797599883808200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13226564552641306448777334353609210845838041 : Int) * 1 * (12561359281210441813863797599883808200000000 : Int) = (13226564552641306448777334353609210845838041 : Int) * 1570169910151305226732974699985476025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F00LogArgument / pow2z q11EdgeS001G024082F00LogK) = N3.frac (13226564552641306448777334353609210845838041) (12561359281210441813863797599883808200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12561359281210441813863797599883808200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1157737884539 : Int)-1) * 12561359281210441813863797599883808200000000 < (13226564552641306448777334353609210845838041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8634936171400266758586337626840643173026815 rfl
  have hInt18 : (13226564552641306448777334353609210845838041 : Int) * 1099511627776 ≤ (1157737884539 : Int) * 12561359281210441813863797599883808200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3926423109810175055277459973043165026973184 rfl
  have hBridge19 : (rup (q11EdgeS001G024082F00LogArgument / pow2z q11EdgeS001G024082F00LogK)) = N3.frac (1157737884539) 1099511627776 := root129_rup_cert (1157737884539 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082F00LogUp = N3.frac (1157737884539) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1157737884539 : Int) * 1099511627776 = (1157737884539 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G024082F00LogArgument / pow2z q11EdgeS001G024082F00LogK)) = q11EdgeS001G024082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082F00LogY_exact : logCoordinate q11EdgeS001G024082F00LogDown = q11EdgeS001G024082F00LogY := by
  have hBridge1 : q11EdgeS001G024082F00LogDown = N3.frac (578868942269) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((578868942269 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (29113128381 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G024082F00LogDown - (1 : Rat)) = N3.frac (29113128381) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((578868942269 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1128624756157 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G024082F00LogDown + (1 : Rat)) = N3.frac (1128624756157) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29113128381 : Int) * 549755813888 * (1128624756157 : Int) = (29113128381 : Int) * 549755813888 * (1128624756157 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G024082F00LogDown - (1 : Rat)) / (q11EdgeS001G024082F00LogDown + (1 : Rat))) = N3.frac (29113128381) (1128624756157) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G024082F00LogDown = ((q11EdgeS001G024082F00LogDown - (1 : Rat)) / (q11EdgeS001G024082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G024082F00LogDown = N3.frac (29113128381) (1128624756157) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G024082F00LogY = N3.frac (29113128381) (1128624756157) := rfl
  have hInt23 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29113128381 : Int) * 1128624756157 = (29113128381 : Int) * 1128624756157 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G024082F00LogDown = q11EdgeS001G024082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G024082F00LogH0 : Rat := ((1291376279598572388663290116144779958929095020619060189255303500035749292113412078686211606385241052146476667458213276447468 : Rat) / 1291089804262703347731169238053126432411588139627233339122149262869837098757794823972140931539363190527652727695231382525865)
def q11EdgeS001G024082F00LogH1 : Rat := ((1013983156709439903066540703879822556669048377669124821208830601125566796855815962256305675789832769 : Rat) / 3040734921553863334771354499798478383310720388190750462155297534602990184262106951993893450803213155)
def q11EdgeS001G024082F00LogH2 : Rat := ((159218903289126180422398171464127064595178415077752775472613906881204356448 : Rat) / 795716131754228356390280070550837734812665132313964251817480976651977627865)
def q11EdgeS001G024082F00LogH3 : Rat := ((17857300125563513529192640790954465776927109283175 : Rat) / 124936407546572128569984653750454372308470252400477)
def q11EdgeS001G024082F00LogH4 : Rat := ((14019360410512082092625588 : Rat) / 126105590180834323231456251)
def q11EdgeS001G024082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082F00LogP1 : Rat := ((847574244128587681161 : Rat) / 1273793840210447709408649)
def q11EdgeS001G024082F00LogP2 : Rat := ((718382099310146749312030026314362994307921 : Rat) / 1622550747358079591817982516239667172837276005201)
def q11EdgeS001G024082F00LogP3 : Rat := ((608882164818305640915064357911352234367482193453608203404776281 : Rat) / 2066795147413580146468259923508669441071857486529777277448002536758383449)
def q11EdgeS001G024082F00LogP4 : Rat := ((516072840609253546633796878618293840998629687315114468871158975462133971045763342241 : Rat) / 2632670927752262627507666233591756176026597738693290443424500029959298860832993032029344979050401)
def q11EdgeS001G024082F00LogP5 : Rat := ((437410047794681184076573402285215284708875948910206359797319167490555201061099059900328263195947431221801 : Rat) / 3353480011071956747353686332605523201069060102927878802914673410051524931838428114213353068933410884487409682325276318249)
def q11EdgeS001G024082F00LogP6 : Rat := ((370737490633826315577166774842083588176834544301739558514371727424848827371458502177046297824838419028637358046709923660190961 : Rat) / 4271642181372322488403346136437325757749631098243542483457431663639856827343048975373709551620706455859341923364902282008123459399998783717135601)
theorem q11EdgeS001G024082F00LogH6_exact : hsum (q11EdgeS001G024082F00LogY ^ 2) 6 0 = q11EdgeS001G024082F00LogH6 := by
  have hBridge1 : q11EdgeS001G024082F00LogY = N3.frac (29113128381) (1128624756157) := rfl
  have hInt2 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29113128381 : Int) * (29113128381 : Int) * (1273793840210447709408649 : Int) = (847574244128587681161 : Int) * 1128624756157 * 1128624756157 := rfl
  have hBridge6 : (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) = N3.frac (847574244128587681161) (1273793840210447709408649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F00LogY ^ 2) = (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) := pow_two q11EdgeS001G024082F00LogY
  have hBridge8 : (q11EdgeS001G024082F00LogY ^ 2) = N3.frac (847574244128587681161) (1273793840210447709408649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G024082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G024082F00LogH5_exact : hsum (q11EdgeS001G024082F00LogY ^ 2) 5 1 = q11EdgeS001G024082F00LogH5 := by
  have hBridge1 : q11EdgeS001G024082F00LogY = N3.frac (29113128381) (1128624756157) := rfl
  have hInt2 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29113128381 : Int) * (29113128381 : Int) * (1273793840210447709408649 : Int) = (847574244128587681161 : Int) * 1128624756157 * 1128624756157 := rfl
  have hBridge6 : (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) = N3.frac (847574244128587681161) (1273793840210447709408649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F00LogY ^ 2) = (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) := pow_two q11EdgeS001G024082F00LogY
  have hBridge8 : (q11EdgeS001G024082F00LogY ^ 2) = N3.frac (847574244128587681161) (1273793840210447709408649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (847574244128587681161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1273793840210447709408649 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G024082F00LogY ^ 2) * q11EdgeS001G024082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082F00LogY ^ 2) * q11EdgeS001G024082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082F00LogY ^ 2) * q11EdgeS001G024082F00LogH6)) = q11EdgeS001G024082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F00LogY ^ 2) 5 0 q11EdgeS001G024082F00LogH6 q11EdgeS001G024082F00LogH5 q11EdgeS001G024082F00LogH6_exact hBridge32
theorem q11EdgeS001G024082F00LogH4_exact : hsum (q11EdgeS001G024082F00LogY ^ 2) 4 2 = q11EdgeS001G024082F00LogH4 := by
  have hBridge1 : q11EdgeS001G024082F00LogY = N3.frac (29113128381) (1128624756157) := rfl
  have hInt2 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29113128381 : Int) * (29113128381 : Int) * (1273793840210447709408649 : Int) = (847574244128587681161 : Int) * 1128624756157 * 1128624756157 := rfl
  have hBridge6 : (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) = N3.frac (847574244128587681161) (1273793840210447709408649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F00LogY ^ 2) = (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) := pow_two q11EdgeS001G024082F00LogY
  have hBridge8 : (q11EdgeS001G024082F00LogY ^ 2) = N3.frac (847574244128587681161) (1273793840210447709408649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F00LogH4 = N3.frac (14019360410512082092625588) (126105590180834323231456251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14011732242314924803495139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (847574244128587681161 : Int) * (1 : Int) * (14011732242314924803495139 : Int) = (847574244128587681161 : Int) * 1273793840210447709408649 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G024082F00LogY ^ 2) * q11EdgeS001G024082F00LogH5) = N3.frac (847574244128587681161) (14011732242314924803495139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14011732242314924803495139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126105590180834323231456251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14011732242314924803495139 + (847574244128587681161 : Int) * 9) * (126105590180834323231456251 : Int) = (14019360410512082092625588 : Int) * 9 * 14011732242314924803495139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082F00LogY ^ 2) * q11EdgeS001G024082F00LogH5)) = N3.frac (14019360410512082092625588) (126105590180834323231456251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126105590180834323231456251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126105590180834323231456251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14019360410512082092625588 : Int) * 126105590180834323231456251 = (14019360410512082092625588 : Int) * 126105590180834323231456251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082F00LogY ^ 2) * q11EdgeS001G024082F00LogH5)) = q11EdgeS001G024082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F00LogY ^ 2) 4 1 q11EdgeS001G024082F00LogH5 q11EdgeS001G024082F00LogH4 q11EdgeS001G024082F00LogH5_exact hBridge32
theorem q11EdgeS001G024082F00LogH3_exact : hsum (q11EdgeS001G024082F00LogY ^ 2) 3 3 = q11EdgeS001G024082F00LogH3 := by
  have hBridge1 : q11EdgeS001G024082F00LogY = N3.frac (29113128381) (1128624756157) := rfl
  have hInt2 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29113128381 : Int) * (29113128381 : Int) * (1273793840210447709408649 : Int) = (847574244128587681161 : Int) * 1128624756157 * 1128624756157 := rfl
  have hBridge6 : (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) = N3.frac (847574244128587681161) (1273793840210447709408649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F00LogY ^ 2) = (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) := pow_two q11EdgeS001G024082F00LogY
  have hBridge8 : (q11EdgeS001G024082F00LogY ^ 2) = N3.frac (847574244128587681161) (1273793840210447709408649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F00LogH3 = N3.frac (17857300125563513529192640790954465776927109283175) (124936407546572128569984653750454372308470252400477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F00LogH4 = N3.frac (14019360410512082092625588) (126105590180834323231456251) := rfl
  have hInt19 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126105590180834323231456251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17848058220938875509997807678636338901210036057211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (847574244128587681161 : Int) * (14019360410512082092625588 : Int) * (17848058220938875509997807678636338901210036057211 : Int) = (1320272089234002742119016045446696531010460852 : Int) * 1273793840210447709408649 * 126105590180834323231456251 := rfl
  have hBridge23 : ((q11EdgeS001G024082F00LogY ^ 2) * q11EdgeS001G024082F00LogH4) = N3.frac (1320272089234002742119016045446696531010460852) (17848058220938875509997807678636338901210036057211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17848058220938875509997807678636338901210036057211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (124936407546572128569984653750454372308470252400477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17848058220938875509997807678636338901210036057211 + (1320272089234002742119016045446696531010460852 : Int) * 7) * (124936407546572128569984653750454372308470252400477 : Int) = (17857300125563513529192640790954465776927109283175 : Int) * 7 * 17848058220938875509997807678636338901210036057211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082F00LogY ^ 2) * q11EdgeS001G024082F00LogH4)) = N3.frac (17857300125563513529192640790954465776927109283175) (124936407546572128569984653750454372308470252400477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (124936407546572128569984653750454372308470252400477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124936407546572128569984653750454372308470252400477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17857300125563513529192640790954465776927109283175 : Int) * 124936407546572128569984653750454372308470252400477 = (17857300125563513529192640790954465776927109283175 : Int) * 124936407546572128569984653750454372308470252400477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082F00LogY ^ 2) * q11EdgeS001G024082F00LogH4)) = q11EdgeS001G024082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F00LogY ^ 2) 3 2 q11EdgeS001G024082F00LogH4 q11EdgeS001G024082F00LogH3 q11EdgeS001G024082F00LogH4_exact hBridge32
theorem q11EdgeS001G024082F00LogH2_exact : hsum (q11EdgeS001G024082F00LogY ^ 2) 2 4 = q11EdgeS001G024082F00LogH2 := by
  have hBridge1 : q11EdgeS001G024082F00LogY = N3.frac (29113128381) (1128624756157) := rfl
  have hInt2 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29113128381 : Int) * (29113128381 : Int) * (1273793840210447709408649 : Int) = (847574244128587681161 : Int) * 1128624756157 * 1128624756157 := rfl
  have hBridge6 : (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) = N3.frac (847574244128587681161) (1273793840210447709408649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F00LogY ^ 2) = (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) := pow_two q11EdgeS001G024082F00LogY
  have hBridge8 : (q11EdgeS001G024082F00LogY ^ 2) = N3.frac (847574244128587681161) (1273793840210447709408649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F00LogH2 = N3.frac (159218903289126180422398171464127064595178415077752775472613906881204356448) (795716131754228356390280070550837734812665132313964251817480976651977627865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F00LogH3 = N3.frac (17857300125563513529192640790954465776927109283175) (124936407546572128569984653750454372308470252400477) := rfl
  have hInt19 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (124936407546572128569984653750454372308470252400477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (159143226350845671278056014110167546962533026462792850363496195330395525573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (847574244128587681161 : Int) * (17857300125563513529192640790954465776927109283175 : Int) * (159143226350845671278056014110167546962533026462792850363496195330395525573 : Int) = (15135387656101828868431470791903526529077722991985021823542310161766175 : Int) * 1273793840210447709408649 * 124936407546572128569984653750454372308470252400477 := rfl
  have hBridge23 : ((q11EdgeS001G024082F00LogY ^ 2) * q11EdgeS001G024082F00LogH3) = N3.frac (15135387656101828868431470791903526529077722991985021823542310161766175) (159143226350845671278056014110167546962533026462792850363496195330395525573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (159143226350845671278056014110167546962533026462792850363496195330395525573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (795716131754228356390280070550837734812665132313964251817480976651977627865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 159143226350845671278056014110167546962533026462792850363496195330395525573 + (15135387656101828868431470791903526529077722991985021823542310161766175 : Int) * 5) * (795716131754228356390280070550837734812665132313964251817480976651977627865 : Int) = (159218903289126180422398171464127064595178415077752775472613906881204356448 : Int) * 5 * 159143226350845671278056014110167546962533026462792850363496195330395525573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082F00LogY ^ 2) * q11EdgeS001G024082F00LogH3)) = N3.frac (159218903289126180422398171464127064595178415077752775472613906881204356448) (795716131754228356390280070550837734812665132313964251817480976651977627865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (795716131754228356390280070550837734812665132313964251817480976651977627865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (795716131754228356390280070550837734812665132313964251817480976651977627865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (159218903289126180422398171464127064595178415077752775472613906881204356448 : Int) * 795716131754228356390280070550837734812665132313964251817480976651977627865 = (159218903289126180422398171464127064595178415077752775472613906881204356448 : Int) * 795716131754228356390280070550837734812665132313964251817480976651977627865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082F00LogY ^ 2) * q11EdgeS001G024082F00LogH3)) = q11EdgeS001G024082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F00LogY ^ 2) 2 3 q11EdgeS001G024082F00LogH3 q11EdgeS001G024082F00LogH2 q11EdgeS001G024082F00LogH3_exact hBridge32
theorem q11EdgeS001G024082F00LogH1_exact : hsum (q11EdgeS001G024082F00LogY ^ 2) 1 5 = q11EdgeS001G024082F00LogH1 := by
  have hBridge1 : q11EdgeS001G024082F00LogY = N3.frac (29113128381) (1128624756157) := rfl
  have hInt2 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29113128381 : Int) * (29113128381 : Int) * (1273793840210447709408649 : Int) = (847574244128587681161 : Int) * 1128624756157 * 1128624756157 := rfl
  have hBridge6 : (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) = N3.frac (847574244128587681161) (1273793840210447709408649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F00LogY ^ 2) = (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) := pow_two q11EdgeS001G024082F00LogY
  have hBridge8 : (q11EdgeS001G024082F00LogY ^ 2) = N3.frac (847574244128587681161) (1273793840210447709408649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F00LogH1 = N3.frac (1013983156709439903066540703879822556669048377669124821208830601125566796855815962256305675789832769) (3040734921553863334771354499798478383310720388190750462155297534602990184262106951993893450803213155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F00LogH2 = N3.frac (159218903289126180422398171464127064595178415077752775472613906881204356448) (795716131754228356390280070550837734812665132313964251817480976651977627865) := rfl
  have hInt19 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (795716131754228356390280070550837734812665132313964251817480976651977627865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1013578307184621111590451499932826127770240129396916820718432511534330061420702317331297816934404385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (847574244128587681161 : Int) * (159218903289126180422398171464127064595178415077752775472613906881204356448 : Int) * (1013578307184621111590451499932826127770240129396916820718432511534330061420702317331297816934404385 : Int) = (134949841606263825363067982332142966269416090736000163466029863745578478371214975002619618476128 : Int) * 1273793840210447709408649 * 795716131754228356390280070550837734812665132313964251817480976651977627865 := rfl
  have hBridge23 : ((q11EdgeS001G024082F00LogY ^ 2) * q11EdgeS001G024082F00LogH2) = N3.frac (134949841606263825363067982332142966269416090736000163466029863745578478371214975002619618476128) (1013578307184621111590451499932826127770240129396916820718432511534330061420702317331297816934404385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1013578307184621111590451499932826127770240129396916820718432511534330061420702317331297816934404385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3040734921553863334771354499798478383310720388190750462155297534602990184262106951993893450803213155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1013578307184621111590451499932826127770240129396916820718432511534330061420702317331297816934404385 + (134949841606263825363067982332142966269416090736000163466029863745578478371214975002619618476128 : Int) * 3) * (3040734921553863334771354499798478383310720388190750462155297534602990184262106951993893450803213155 : Int) = (1013983156709439903066540703879822556669048377669124821208830601125566796855815962256305675789832769 : Int) * 3 * 1013578307184621111590451499932826127770240129396916820718432511534330061420702317331297816934404385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082F00LogY ^ 2) * q11EdgeS001G024082F00LogH2)) = N3.frac (1013983156709439903066540703879822556669048377669124821208830601125566796855815962256305675789832769) (3040734921553863334771354499798478383310720388190750462155297534602990184262106951993893450803213155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3040734921553863334771354499798478383310720388190750462155297534602990184262106951993893450803213155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3040734921553863334771354499798478383310720388190750462155297534602990184262106951993893450803213155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1013983156709439903066540703879822556669048377669124821208830601125566796855815962256305675789832769 : Int) * 3040734921553863334771354499798478383310720388190750462155297534602990184262106951993893450803213155 = (1013983156709439903066540703879822556669048377669124821208830601125566796855815962256305675789832769 : Int) * 3040734921553863334771354499798478383310720388190750462155297534602990184262106951993893450803213155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082F00LogY ^ 2) * q11EdgeS001G024082F00LogH2)) = q11EdgeS001G024082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F00LogY ^ 2) 1 4 q11EdgeS001G024082F00LogH2 q11EdgeS001G024082F00LogH1 q11EdgeS001G024082F00LogH2_exact hBridge32
theorem q11EdgeS001G024082F00LogH0_exact : hsum (q11EdgeS001G024082F00LogY ^ 2) 0 6 = q11EdgeS001G024082F00LogH0 := by
  have hBridge1 : q11EdgeS001G024082F00LogY = N3.frac (29113128381) (1128624756157) := rfl
  have hInt2 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29113128381 : Int) * (29113128381 : Int) * (1273793840210447709408649 : Int) = (847574244128587681161 : Int) * 1128624756157 * 1128624756157 := rfl
  have hBridge6 : (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) = N3.frac (847574244128587681161) (1273793840210447709408649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F00LogY ^ 2) = (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) := pow_two q11EdgeS001G024082F00LogY
  have hBridge8 : (q11EdgeS001G024082F00LogY ^ 2) = N3.frac (847574244128587681161) (1273793840210447709408649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F00LogH0 = N3.frac (1291376279598572388663290116144779958929095020619060189255303500035749292113412078686211606385241052146476667458213276447468) (1291089804262703347731169238053126432411588139627233339122149262869837098757794823972140931539363190527652727695231382525865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F00LogH1 = N3.frac (1013983156709439903066540703879822556669048377669124821208830601125566796855815962256305675789832769) (3040734921553863334771354499798478383310720388190750462155297534602990184262106951993893450803213155) := rfl
  have hInt19 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3040734921553863334771354499798478383310720388190750462155297534602990184262106951993893450803213155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1291089804262703347731169238053126432411588139627233339122149262869837098757794823972140931539363190527652727695231382525865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (847574244128587681161 : Int) * (1013983156709439903066540703879822556669048377669124821208830601125566796855815962256305675789832769 : Int) * (1291089804262703347731169238053126432411588139627233339122149262869837098757794823972140931539363190527652727695231382525865 : Int) = (286475335869040932120878091653526517506880991826850133154237165912193355617254714070674845877861618823939762981893921603 : Int) * 1273793840210447709408649 * 3040734921553863334771354499798478383310720388190750462155297534602990184262106951993893450803213155 := rfl
  have hBridge23 : ((q11EdgeS001G024082F00LogY ^ 2) * q11EdgeS001G024082F00LogH1) = N3.frac (286475335869040932120878091653526517506880991826850133154237165912193355617254714070674845877861618823939762981893921603) (1291089804262703347731169238053126432411588139627233339122149262869837098757794823972140931539363190527652727695231382525865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1291089804262703347731169238053126432411588139627233339122149262869837098757794823972140931539363190527652727695231382525865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1291089804262703347731169238053126432411588139627233339122149262869837098757794823972140931539363190527652727695231382525865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1291089804262703347731169238053126432411588139627233339122149262869837098757794823972140931539363190527652727695231382525865 + (286475335869040932120878091653526517506880991826850133154237165912193355617254714070674845877861618823939762981893921603 : Int) * 1) * (1291089804262703347731169238053126432411588139627233339122149262869837098757794823972140931539363190527652727695231382525865 : Int) = (1291376279598572388663290116144779958929095020619060189255303500035749292113412078686211606385241052146476667458213276447468 : Int) * 1 * 1291089804262703347731169238053126432411588139627233339122149262869837098757794823972140931539363190527652727695231382525865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082F00LogY ^ 2) * q11EdgeS001G024082F00LogH1)) = N3.frac (1291376279598572388663290116144779958929095020619060189255303500035749292113412078686211606385241052146476667458213276447468) (1291089804262703347731169238053126432411588139627233339122149262869837098757794823972140931539363190527652727695231382525865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1291089804262703347731169238053126432411588139627233339122149262869837098757794823972140931539363190527652727695231382525865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1291089804262703347731169238053126432411588139627233339122149262869837098757794823972140931539363190527652727695231382525865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1291376279598572388663290116144779958929095020619060189255303500035749292113412078686211606385241052146476667458213276447468 : Int) * 1291089804262703347731169238053126432411588139627233339122149262869837098757794823972140931539363190527652727695231382525865 = (1291376279598572388663290116144779958929095020619060189255303500035749292113412078686211606385241052146476667458213276447468 : Int) * 1291089804262703347731169238053126432411588139627233339122149262869837098757794823972140931539363190527652727695231382525865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082F00LogY ^ 2) * q11EdgeS001G024082F00LogH1)) = q11EdgeS001G024082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F00LogY ^ 2) 0 5 q11EdgeS001G024082F00LogH1 q11EdgeS001G024082F00LogH0 q11EdgeS001G024082F00LogH1_exact hBridge32
theorem q11EdgeS001G024082F00LogP0_exact : (q11EdgeS001G024082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G024082F00LogP0 := by
  have hBridge1 : q11EdgeS001G024082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G024082F00LogP1_exact : (q11EdgeS001G024082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G024082F00LogP1 := by
  have hBridge1 : q11EdgeS001G024082F00LogP1 = N3.frac (847574244128587681161) (1273793840210447709408649) := rfl
  have hBridge2 : q11EdgeS001G024082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082F00LogY = N3.frac (29113128381) (1128624756157) := rfl
  have hInt4 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29113128381 : Int) * (29113128381 : Int) * (1273793840210447709408649 : Int) = (847574244128587681161 : Int) * 1128624756157 * 1128624756157 := rfl
  have hBridge8 : (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) = N3.frac (847574244128587681161) (1273793840210447709408649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F00LogY ^ 2) = (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) := pow_two q11EdgeS001G024082F00LogY
  have hBridge10 : (q11EdgeS001G024082F00LogY ^ 2) = N3.frac (847574244128587681161) (1273793840210447709408649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (847574244128587681161 : Int) * (1273793840210447709408649 : Int) = (847574244128587681161 : Int) * 1 * 1273793840210447709408649 := rfl
  have hBridge15 : (q11EdgeS001G024082F00LogP0 * (q11EdgeS001G024082F00LogY ^ 2)) = N3.frac (847574244128587681161) (1273793840210447709408649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (847574244128587681161 : Int) * 1273793840210447709408649 = (847574244128587681161 : Int) * 1273793840210447709408649 := rfl
  have hBridge19 : (q11EdgeS001G024082F00LogP0 * (q11EdgeS001G024082F00LogY ^ 2)) = q11EdgeS001G024082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F00LogY ^ 2) 0 q11EdgeS001G024082F00LogP0 q11EdgeS001G024082F00LogP1 q11EdgeS001G024082F00LogP0_exact hBridge19
theorem q11EdgeS001G024082F00LogP2_exact : (q11EdgeS001G024082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G024082F00LogP2 := by
  have hBridge1 : q11EdgeS001G024082F00LogP2 = N3.frac (718382099310146749312030026314362994307921) (1622550747358079591817982516239667172837276005201) := rfl
  have hBridge2 : q11EdgeS001G024082F00LogP1 = N3.frac (847574244128587681161) (1273793840210447709408649) := rfl
  have hBridge3 : q11EdgeS001G024082F00LogY = N3.frac (29113128381) (1128624756157) := rfl
  have hInt4 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29113128381 : Int) * (29113128381 : Int) * (1273793840210447709408649 : Int) = (847574244128587681161 : Int) * 1128624756157 * 1128624756157 := rfl
  have hBridge8 : (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) = N3.frac (847574244128587681161) (1273793840210447709408649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F00LogY ^ 2) = (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) := pow_two q11EdgeS001G024082F00LogY
  have hBridge10 : (q11EdgeS001G024082F00LogY ^ 2) = N3.frac (847574244128587681161) (1273793840210447709408649) := hBridge9.trans hBridge8
  have hInt11 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1622550747358079591817982516239667172837276005201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (847574244128587681161 : Int) * (847574244128587681161 : Int) * (1622550747358079591817982516239667172837276005201 : Int) = (718382099310146749312030026314362994307921 : Int) * 1273793840210447709408649 * 1273793840210447709408649 := rfl
  have hBridge15 : (q11EdgeS001G024082F00LogP1 * (q11EdgeS001G024082F00LogY ^ 2)) = N3.frac (718382099310146749312030026314362994307921) (1622550747358079591817982516239667172837276005201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1622550747358079591817982516239667172837276005201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1622550747358079591817982516239667172837276005201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (718382099310146749312030026314362994307921 : Int) * 1622550747358079591817982516239667172837276005201 = (718382099310146749312030026314362994307921 : Int) * 1622550747358079591817982516239667172837276005201 := rfl
  have hBridge19 : (q11EdgeS001G024082F00LogP1 * (q11EdgeS001G024082F00LogY ^ 2)) = q11EdgeS001G024082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F00LogY ^ 2) 1 q11EdgeS001G024082F00LogP1 q11EdgeS001G024082F00LogP2 q11EdgeS001G024082F00LogP1_exact hBridge19
theorem q11EdgeS001G024082F00LogP3_exact : (q11EdgeS001G024082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G024082F00LogP3 := by
  have hBridge1 : q11EdgeS001G024082F00LogP3 = N3.frac (608882164818305640915064357911352234367482193453608203404776281) (2066795147413580146468259923508669441071857486529777277448002536758383449) := rfl
  have hBridge2 : q11EdgeS001G024082F00LogP2 = N3.frac (718382099310146749312030026314362994307921) (1622550747358079591817982516239667172837276005201) := rfl
  have hBridge3 : q11EdgeS001G024082F00LogY = N3.frac (29113128381) (1128624756157) := rfl
  have hInt4 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29113128381 : Int) * (29113128381 : Int) * (1273793840210447709408649 : Int) = (847574244128587681161 : Int) * 1128624756157 * 1128624756157 := rfl
  have hBridge8 : (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) = N3.frac (847574244128587681161) (1273793840210447709408649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F00LogY ^ 2) = (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) := pow_two q11EdgeS001G024082F00LogY
  have hBridge10 : (q11EdgeS001G024082F00LogY ^ 2) = N3.frac (847574244128587681161) (1273793840210447709408649) := hBridge9.trans hBridge8
  have hInt11 : (1622550747358079591817982516239667172837276005201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2066795147413580146468259923508669441071857486529777277448002536758383449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (718382099310146749312030026314362994307921 : Int) * (847574244128587681161 : Int) * (2066795147413580146468259923508669441071857486529777277448002536758383449 : Int) = (608882164818305640915064357911352234367482193453608203404776281 : Int) * 1622550747358079591817982516239667172837276005201 * 1273793840210447709408649 := rfl
  have hBridge15 : (q11EdgeS001G024082F00LogP2 * (q11EdgeS001G024082F00LogY ^ 2)) = N3.frac (608882164818305640915064357911352234367482193453608203404776281) (2066795147413580146468259923508669441071857486529777277448002536758383449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2066795147413580146468259923508669441071857486529777277448002536758383449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2066795147413580146468259923508669441071857486529777277448002536758383449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (608882164818305640915064357911352234367482193453608203404776281 : Int) * 2066795147413580146468259923508669441071857486529777277448002536758383449 = (608882164818305640915064357911352234367482193453608203404776281 : Int) * 2066795147413580146468259923508669441071857486529777277448002536758383449 := rfl
  have hBridge19 : (q11EdgeS001G024082F00LogP2 * (q11EdgeS001G024082F00LogY ^ 2)) = q11EdgeS001G024082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F00LogY ^ 2) 2 q11EdgeS001G024082F00LogP2 q11EdgeS001G024082F00LogP3 q11EdgeS001G024082F00LogP2_exact hBridge19
theorem q11EdgeS001G024082F00LogP4_exact : (q11EdgeS001G024082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G024082F00LogP4 := by
  have hBridge1 : q11EdgeS001G024082F00LogP4 = N3.frac (516072840609253546633796878618293840998629687315114468871158975462133971045763342241) (2632670927752262627507666233591756176026597738693290443424500029959298860832993032029344979050401) := rfl
  have hBridge2 : q11EdgeS001G024082F00LogP3 = N3.frac (608882164818305640915064357911352234367482193453608203404776281) (2066795147413580146468259923508669441071857486529777277448002536758383449) := rfl
  have hBridge3 : q11EdgeS001G024082F00LogY = N3.frac (29113128381) (1128624756157) := rfl
  have hInt4 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29113128381 : Int) * (29113128381 : Int) * (1273793840210447709408649 : Int) = (847574244128587681161 : Int) * 1128624756157 * 1128624756157 := rfl
  have hBridge8 : (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) = N3.frac (847574244128587681161) (1273793840210447709408649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F00LogY ^ 2) = (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) := pow_two q11EdgeS001G024082F00LogY
  have hBridge10 : (q11EdgeS001G024082F00LogY ^ 2) = N3.frac (847574244128587681161) (1273793840210447709408649) := hBridge9.trans hBridge8
  have hInt11 : (2066795147413580146468259923508669441071857486529777277448002536758383449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2632670927752262627507666233591756176026597738693290443424500029959298860832993032029344979050401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (608882164818305640915064357911352234367482193453608203404776281 : Int) * (847574244128587681161 : Int) * (2632670927752262627507666233591756176026597738693290443424500029959298860832993032029344979050401 : Int) = (516072840609253546633796878618293840998629687315114468871158975462133971045763342241 : Int) * 2066795147413580146468259923508669441071857486529777277448002536758383449 * 1273793840210447709408649 := rfl
  have hBridge15 : (q11EdgeS001G024082F00LogP3 * (q11EdgeS001G024082F00LogY ^ 2)) = N3.frac (516072840609253546633796878618293840998629687315114468871158975462133971045763342241) (2632670927752262627507666233591756176026597738693290443424500029959298860832993032029344979050401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2632670927752262627507666233591756176026597738693290443424500029959298860832993032029344979050401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2632670927752262627507666233591756176026597738693290443424500029959298860832993032029344979050401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (516072840609253546633796878618293840998629687315114468871158975462133971045763342241 : Int) * 2632670927752262627507666233591756176026597738693290443424500029959298860832993032029344979050401 = (516072840609253546633796878618293840998629687315114468871158975462133971045763342241 : Int) * 2632670927752262627507666233591756176026597738693290443424500029959298860832993032029344979050401 := rfl
  have hBridge19 : (q11EdgeS001G024082F00LogP3 * (q11EdgeS001G024082F00LogY ^ 2)) = q11EdgeS001G024082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F00LogY ^ 2) 3 q11EdgeS001G024082F00LogP3 q11EdgeS001G024082F00LogP4 q11EdgeS001G024082F00LogP3_exact hBridge19
theorem q11EdgeS001G024082F00LogP5_exact : (q11EdgeS001G024082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G024082F00LogP5 := by
  have hBridge1 : q11EdgeS001G024082F00LogP5 = N3.frac (437410047794681184076573402285215284708875948910206359797319167490555201061099059900328263195947431221801) (3353480011071956747353686332605523201069060102927878802914673410051524931838428114213353068933410884487409682325276318249) := rfl
  have hBridge2 : q11EdgeS001G024082F00LogP4 = N3.frac (516072840609253546633796878618293840998629687315114468871158975462133971045763342241) (2632670927752262627507666233591756176026597738693290443424500029959298860832993032029344979050401) := rfl
  have hBridge3 : q11EdgeS001G024082F00LogY = N3.frac (29113128381) (1128624756157) := rfl
  have hInt4 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29113128381 : Int) * (29113128381 : Int) * (1273793840210447709408649 : Int) = (847574244128587681161 : Int) * 1128624756157 * 1128624756157 := rfl
  have hBridge8 : (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) = N3.frac (847574244128587681161) (1273793840210447709408649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F00LogY ^ 2) = (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) := pow_two q11EdgeS001G024082F00LogY
  have hBridge10 : (q11EdgeS001G024082F00LogY ^ 2) = N3.frac (847574244128587681161) (1273793840210447709408649) := hBridge9.trans hBridge8
  have hInt11 : (2632670927752262627507666233591756176026597738693290443424500029959298860832993032029344979050401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3353480011071956747353686332605523201069060102927878802914673410051524931838428114213353068933410884487409682325276318249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (516072840609253546633796878618293840998629687315114468871158975462133971045763342241 : Int) * (847574244128587681161 : Int) * (3353480011071956747353686332605523201069060102927878802914673410051524931838428114213353068933410884487409682325276318249 : Int) = (437410047794681184076573402285215284708875948910206359797319167490555201061099059900328263195947431221801 : Int) * 2632670927752262627507666233591756176026597738693290443424500029959298860832993032029344979050401 * 1273793840210447709408649 := rfl
  have hBridge15 : (q11EdgeS001G024082F00LogP4 * (q11EdgeS001G024082F00LogY ^ 2)) = N3.frac (437410047794681184076573402285215284708875948910206359797319167490555201061099059900328263195947431221801) (3353480011071956747353686332605523201069060102927878802914673410051524931838428114213353068933410884487409682325276318249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3353480011071956747353686332605523201069060102927878802914673410051524931838428114213353068933410884487409682325276318249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3353480011071956747353686332605523201069060102927878802914673410051524931838428114213353068933410884487409682325276318249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (437410047794681184076573402285215284708875948910206359797319167490555201061099059900328263195947431221801 : Int) * 3353480011071956747353686332605523201069060102927878802914673410051524931838428114213353068933410884487409682325276318249 = (437410047794681184076573402285215284708875948910206359797319167490555201061099059900328263195947431221801 : Int) * 3353480011071956747353686332605523201069060102927878802914673410051524931838428114213353068933410884487409682325276318249 := rfl
  have hBridge19 : (q11EdgeS001G024082F00LogP4 * (q11EdgeS001G024082F00LogY ^ 2)) = q11EdgeS001G024082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F00LogY ^ 2) 4 q11EdgeS001G024082F00LogP4 q11EdgeS001G024082F00LogP5 q11EdgeS001G024082F00LogP4_exact hBridge19
theorem q11EdgeS001G024082F00LogP6_exact : (q11EdgeS001G024082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G024082F00LogP6 := by
  have hBridge1 : q11EdgeS001G024082F00LogP6 = N3.frac (370737490633826315577166774842083588176834544301739558514371727424848827371458502177046297824838419028637358046709923660190961) (4271642181372322488403346136437325757749631098243542483457431663639856827343048975373709551620706455859341923364902282008123459399998783717135601) := rfl
  have hBridge2 : q11EdgeS001G024082F00LogP5 = N3.frac (437410047794681184076573402285215284708875948910206359797319167490555201061099059900328263195947431221801) (3353480011071956747353686332605523201069060102927878802914673410051524931838428114213353068933410884487409682325276318249) := rfl
  have hBridge3 : q11EdgeS001G024082F00LogY = N3.frac (29113128381) (1128624756157) := rfl
  have hInt4 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29113128381 : Int) * (29113128381 : Int) * (1273793840210447709408649 : Int) = (847574244128587681161 : Int) * 1128624756157 * 1128624756157 := rfl
  have hBridge8 : (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) = N3.frac (847574244128587681161) (1273793840210447709408649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F00LogY ^ 2) = (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) := pow_two q11EdgeS001G024082F00LogY
  have hBridge10 : (q11EdgeS001G024082F00LogY ^ 2) = N3.frac (847574244128587681161) (1273793840210447709408649) := hBridge9.trans hBridge8
  have hInt11 : (3353480011071956747353686332605523201069060102927878802914673410051524931838428114213353068933410884487409682325276318249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4271642181372322488403346136437325757749631098243542483457431663639856827343048975373709551620706455859341923364902282008123459399998783717135601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (437410047794681184076573402285215284708875948910206359797319167490555201061099059900328263195947431221801 : Int) * (847574244128587681161 : Int) * (4271642181372322488403346136437325757749631098243542483457431663639856827343048975373709551620706455859341923364902282008123459399998783717135601 : Int) = (370737490633826315577166774842083588176834544301739558514371727424848827371458502177046297824838419028637358046709923660190961 : Int) * 3353480011071956747353686332605523201069060102927878802914673410051524931838428114213353068933410884487409682325276318249 * 1273793840210447709408649 := rfl
  have hBridge15 : (q11EdgeS001G024082F00LogP5 * (q11EdgeS001G024082F00LogY ^ 2)) = N3.frac (370737490633826315577166774842083588176834544301739558514371727424848827371458502177046297824838419028637358046709923660190961) (4271642181372322488403346136437325757749631098243542483457431663639856827343048975373709551620706455859341923364902282008123459399998783717135601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4271642181372322488403346136437325757749631098243542483457431663639856827343048975373709551620706455859341923364902282008123459399998783717135601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4271642181372322488403346136437325757749631098243542483457431663639856827343048975373709551620706455859341923364902282008123459399998783717135601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (370737490633826315577166774842083588176834544301739558514371727424848827371458502177046297824838419028637358046709923660190961 : Int) * 4271642181372322488403346136437325757749631098243542483457431663639856827343048975373709551620706455859341923364902282008123459399998783717135601 = (370737490633826315577166774842083588176834544301739558514371727424848827371458502177046297824838419028637358046709923660190961 : Int) * 4271642181372322488403346136437325757749631098243542483457431663639856827343048975373709551620706455859341923364902282008123459399998783717135601 := rfl
  have hBridge19 : (q11EdgeS001G024082F00LogP5 * (q11EdgeS001G024082F00LogY ^ 2)) = q11EdgeS001G024082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F00LogY ^ 2) 5 q11EdgeS001G024082F00LogP5 q11EdgeS001G024082F00LogP6 q11EdgeS001G024082F00LogP5_exact hBridge19
def q11EdgeS001G024082F00LogPositive : QI := ⟨((2343107038137 : Rat) / 1099511627776), ((2343107038139 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G024082F00LogPositive_exact : logPos q11EdgeS001G024082F00LogArgument q11EdgeS001G024082F00LogK = q11EdgeS001G024082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G024082F00LogArgument q11EdgeS001G024082F00LogK q11EdgeS001G024082F00LogDown q11EdgeS001G024082F00LogUp q11EdgeS001G024082F00LogY q11EdgeS001G024082F00LogH0 q11EdgeS001G024082F00LogP6 q11EdgeS001G024082F00LogPositive
    q11EdgeS001G024082F00LogDown_exact q11EdgeS001G024082F00LogUp_exact q11EdgeS001G024082F00LogY_exact q11EdgeS001G024082F00LogH0_exact q11EdgeS001G024082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F00LogDown = N3.frac (578868942269) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G024082F00LogUp = N3.frac (1157737884539) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G024082F00LogY = N3.frac (29113128381) (1128624756157) := rfl
  have hBridge7 : q11EdgeS001G024082F00LogH0 = N3.frac (1291376279598572388663290116144779958929095020619060189255303500035749292113412078686211606385241052146476667458213276447468) (1291089804262703347731169238053126432411588139627233339122149262869837098757794823972140931539363190527652727695231382525865) := rfl
  have hBridge8 : q11EdgeS001G024082F00LogP6 = N3.frac (370737490633826315577166774842083588176834544301739558514371727424848827371458502177046297824838419028637358046709923660190961) (4271642181372322488403346136437325757749631098243542483457431663639856827343048975373709551620706455859341923364902282008123459399998783717135601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (578868942269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578868942268 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G024082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1128624756157 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1128624756156 rfl
  have hInt15 : (0 : Int) * 1128624756157 ≤ (29113128381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29113128381 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G024082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1291089804262703347731169238053126432411588139627233339122149262869837098757794823972140931539363190527652727695231382525865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1457155915512782425002718460486209305192020005547899496243276600244227189615828510808594297019852611556333591960606439714948376370500805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29113128381 : Int) * (1291376279598572388663290116144779958929095020619060189255303500035749292113412078686211606385241052146476667458213276447468 : Int) * (1457155915512782425002718460486209305192020005547899496243276600244227189615828510808594297019852611556333591960606439714948376370500805 : Int) = (37596003416131389095476194133171379727298650611430541385355807581659407230827636658747752311225762094771890836532008070093779486389308 : Int) * 1128624756157 * 1291089804262703347731169238053126432411588139627233339122149262869837098757794823972140931539363190527652727695231382525865 := rfl
  have hBridge21 : (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogH0) = N3.frac (37596003416131389095476194133171379727298650611430541385355807581659407230827636658747752311225762094771890836532008070093779486389308) (1457155915512782425002718460486209305192020005547899496243276600244227189615828510808594297019852611556333591960606439714948376370500805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1457155915512782425002718460486209305192020005547899496243276600244227189615828510808594297019852611556333591960606439714948376370500805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1457155915512782425002718460486209305192020005547899496243276600244227189615828510808594297019852611556333591960606439714948376370500805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (37596003416131389095476194133171379727298650611430541385355807581659407230827636658747752311225762094771890836532008070093779486389308 : Int) * (1457155915512782425002718460486209305192020005547899496243276600244227189615828510808594297019852611556333591960606439714948376370500805 : Int) = (75192006832262778190952388266342759454597301222861082770711615163318814461655273317495504622451524189543781673064016140187558972778616 : Int) * 1 * 1457155915512782425002718460486209305192020005547899496243276600244227189615828510808594297019852611556333591960606439714948376370500805 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogH0)) = N3.frac (75192006832262778190952388266342759454597301222861082770711615163318814461655273317495504622451524189543781673064016140187558972778616) (1457155915512782425002718460486209305192020005547899496243276600244227189615828510808594297019852611556333591960606439714948376370500805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4271642181372322488403346136437325757749631098243542483457431663639856827343048975373709551620706455859341923364902282008123459399998783717135601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4821081115341293036102993993499444836053352651311822246392014017665024254826440300020061640646461627896325462148200218963551187658474916798848749741128645357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29113128381 : Int) * (370737490633826315577166774842083588176834544301739558514371727424848827371458502177046297824838419028637358046709923660190961 : Int) * (4821081115341293036102993993499444836053352651311822246392014017665024254826440300020061640646461627896325462148200218963551187658474916798848749741128645357 : Int) = (10793328160472370586654276428225300504125317818452175768655165734076362440782578149094316859955281943761792720306529402185848866568764141 : Int) * 1128624756157 * 4271642181372322488403346136437325757749631098243542483457431663639856827343048975373709551620706455859341923364902282008123459399998783717135601 := rfl
  have hBridge31 : (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogP6) = N3.frac (10793328160472370586654276428225300504125317818452175768655165734076362440782578149094316859955281943761792720306529402185848866568764141) (4821081115341293036102993993499444836053352651311822246392014017665024254826440300020061640646461627896325462148200218963551187658474916798848749741128645357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1128624756157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (29113128381 : Int) * (29113128381 : Int) * (1273793840210447709408649 : Int) = (847574244128587681161 : Int) * 1128624756157 * 1128624756157 := rfl
  have hBridge36 : (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) = N3.frac (847574244128587681161) (1273793840210447709408649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G024082F00LogY ^ 2) = (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogY) := pow_two q11EdgeS001G024082F00LogY
  have hBridge38 : (q11EdgeS001G024082F00LogY ^ 2) = N3.frac (847574244128587681161) (1273793840210447709408649) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1273793840210447709408649 - (847574244128587681161 : Int) * 1) * (1273793840210447709408649 : Int) = (1272946265966319121727488 : Int) * 1 * 1273793840210447709408649 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G024082F00LogY ^ 2)) = N3.frac (1272946265966319121727488) (1273793840210447709408649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4821081115341293036102993993499444836053352651311822246392014017665024254826440300020061640646461627896325462148200218963551187658474916798848749741128645357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1273793840210447709408649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4817873198916180706917347270077684688831978258869721780075984659857047387178738956536759283798082349984649937868408441070470373945894335413795318562117648384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1272946265966319121727488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10793328160472370586654276428225300504125317818452175768655165734076362440782578149094316859955281943761792720306529402185848866568764141 : Int) * 1273793840210447709408649 * (4817873198916180706917347270077684688831978258869721780075984659857047387178738956536759283798082349984649937868408441070470373945894335413795318562117648384 : Int) = (10793328160472370586654276428225300504125317818452175768655165734076362440782578149094316859955281943761792720306529402185848866568764141 : Int) * 4821081115341293036102993993499444836053352651311822246392014017665024254826440300020061640646461627896325462148200218963551187658474916798848749741128645357 * (1272946265966319121727488 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogP6) / ((1 : Rat) - (q11EdgeS001G024082F00LogY ^ 2))) = N3.frac (10793328160472370586654276428225300504125317818452175768655165734076362440782578149094316859955281943761792720306529402185848866568764141) (4817873198916180706917347270077684688831978258869721780075984659857047387178738956536759283798082349984649937868408441070470373945894335413795318562117648384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4817873198916180706917347270077684688831978258869721780075984659857047387178738956536759283798082349984649937868408441070470373945894335413795318562117648384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2408936599458090353458673635038842344415989129434860890037992329928523693589369478268379641899041174992324968934204220535235186972947167706897659281058824192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10793328160472370586654276428225300504125317818452175768655165734076362440782578149094316859955281943761792720306529402185848866568764141 : Int) * (2408936599458090353458673635038842344415989129434860890037992329928523693589369478268379641899041174992324968934204220535235186972947167706897659281058824192 : Int) = (10793328160472370586654276428225300504125317818452175768655165734076362440782578149094316859955281943761792720306529402185848866568764141 : Int) * 1 * 4817873198916180706917347270077684688831978258869721780075984659857047387178738956536759283798082349984649937868408441070470373945894335413795318562117648384 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogP6) / ((1 : Rat) - (q11EdgeS001G024082F00LogY ^ 2)))) = N3.frac (10793328160472370586654276428225300504125317818452175768655165734076362440782578149094316859955281943761792720306529402185848866568764141) (2408936599458090353458673635038842344415989129434860890037992329928523693589369478268379641899041174992324968934204220535235186972947167706897659281058824192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G024082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G024082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G024082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G024082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1157737884539 : Int) * 549755813888 - (578868942269 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G024082F00LogUp - q11EdgeS001G024082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1157737884538 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (578868942269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1157737884538 : Int) = (1 : Int) * 1099511627776 * (578868942269 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G024082F00LogUp - q11EdgeS001G024082F00LogDown) / q11EdgeS001G024082F00LogDown) = N3.frac (1) (1157737884538) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1457155915512782425002718460486209305192020005547899496243276600244227189615828510808594297019852611556333591960606439714948376370500805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2408936599458090353458673635038842344415989129434860890037992329928523693589369478268379641899041174992324968934204220535235186972947167706897659281058824192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (927440590791364786081589349489954302600155814832421442664627047022481622031907249133326162131130852372045113039668624906065546984584659567155598823207647313920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((75192006832262778190952388266342759454597301222861082770711615163318814461655273317495504622451524189543781673064016140187558972778616 : Int) * 2408936599458090353458673635038842344415989129434860890037992329928523693589369478268379641899041174992324968934204220535235186972947167706897659281058824192 - (10793328160472370586654276428225300504125317818452175768655165734076362440782578149094316859955281943761792720306529402185848866568764141 : Int) * 1457155915512782425002718460486209305192020005547899496243276600244227189615828510808594297019852611556333591960606439714948376370500805) * (927440590791364786081589349489954302600155814832421442664627047022481622031907249133326162131130852372045113039668624906065546984584659567155598823207647313920 : Int) = (47857692163821429495732440840897690734380949528486765727705067637087465211567773998551276148147499554625624169632461140894422647159799002444999207723678704019 : Int) * 1457155915512782425002718460486209305192020005547899496243276600244227189615828510808594297019852611556333591960606439714948376370500805 * 2408936599458090353458673635038842344415989129434860890037992329928523693589369478268379641899041174992324968934204220535235186972947167706897659281058824192 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogP6) / ((1 : Rat) - (q11EdgeS001G024082F00LogY ^ 2))))) = N3.frac (47857692163821429495732440840897690734380949528486765727705067637087465211567773998551276148147499554625624169632461140894422647159799002444999207723678704019) (927440590791364786081589349489954302600155814832421442664627047022481622031907249133326162131130852372045113039668624906065546984584659567155598823207647313920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G024082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (927440590791364786081589349489954302600155814832421442664627047022481622031907249133326162131130852372045113039668624906065546984584659567155598823207647313920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (88447627143036345108183798741336279163375455363504547373259262754676973536673283494312874043572507130817900947539198389631800363977876621928748972244992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((47857692163821429495732440840897690734380949528486765727705067637087465211567773998551276148147499554625624169632461140894422647159799002444999207723678704019 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 927440590791364786081589349489954302600155814832421442664627047022481622031907249133326162131130852372045113039668624906065546984584659567155598823207647313920) * (88447627143036345108183798741336279163375455363504547373259262754676973536673283494312874043572507130817900947539198389631800363977876621928748972244992000000000000000000000 : Int) = (188485735330150114507357718610230175989601860110423673486472586247610036312964091728694509758015898702178505588250571753643578311371635012840900100323145846861691446657240867 : Int) * 927440590791364786081589349489954302600155814832421442664627047022481622031907249133326162131130852372045113039668624906065546984584659567155598823207647313920 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogP6) / ((1 : Rat) - (q11EdgeS001G024082F00LogY ^ 2))))) + ((q11EdgeS001G024082F00LogK : Rat) * L2.lo)) = N3.frac (188485735330150114507357718610230175989601860110423673486472586247610036312964091728694509758015898702178505588250571753643578311371635012840900100323145846861691446657240867) (88447627143036345108183798741336279163375455363504547373259262754676973536673283494312874043572507130817900947539198389631800363977876621928748972244992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1457155915512782425002718460486209305192020005547899496243276600244227189615828510808594297019852611556333591960606439714948376370500805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2408936599458090353458673635038842344415989129434860890037992329928523693589369478268379641899041174992324968934204220535235186972947167706897659281058824192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (927440590791364786081589349489954302600155814832421442664627047022481622031907249133326162131130852372045113039668624906065546984584659567155598823207647313920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((75192006832262778190952388266342759454597301222861082770711615163318814461655273317495504622451524189543781673064016140187558972778616 : Int) * 2408936599458090353458673635038842344415989129434860890037992329928523693589369478268379641899041174992324968934204220535235186972947167706897659281058824192 + (10793328160472370586654276428225300504125317818452175768655165734076362440782578149094316859955281943761792720306529402185848866568764141 : Int) * 1457155915512782425002718460486209305192020005547899496243276600244227189615828510808594297019852611556333591960606439714948376370500805) * (927440590791364786081589349489954302600155814832421442664627047022481622031907249133326162131130852372045113039668624906065546984584659567155598823207647313920 : Int) = (47857692163821429504043303524461416086104742378220247115881562357295640553432251613790075227550084729428248151798028237591003041795826642128102834981627092589 : Int) * 1457155915512782425002718460486209305192020005547899496243276600244227189615828510808594297019852611556333591960606439714948376370500805 * 2408936599458090353458673635038842344415989129434860890037992329928523693589369478268379641899041174992324968934204220535235186972947167706897659281058824192 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogP6) / ((1 : Rat) - (q11EdgeS001G024082F00LogY ^ 2))))) = N3.frac (47857692163821429504043303524461416086104742378220247115881562357295640553432251613790075227550084729428248151798028237591003041795826642128102834981627092589) (927440590791364786081589349489954302600155814832421442664627047022481622031907249133326162131130852372045113039668624906065546984584659567155598823207647313920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (927440590791364786081589349489954302600155814832421442664627047022481622031907249133326162131130852372045113039668624906065546984584659567155598823207647313920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1157737884538 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (927440590791364786081589349489954302600155814832421442664627047022481622031907249133326162131130852372045113039668624906065546984584659567155598823207647313920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((47857692163821429504043303524461416086104742378220247115881562357295640553432251613790075227550084729428248151798028237591003041795826642128102834981627092589 : Int) * 1157737884538 + (1 : Int) * 927440590791364786081589349489954302600155814832421442664627047022481622031907249133326162131130852372045113039668624906065546984584659567155598823207647313920) * (927440590791364786081589349489954302600155814832421442664627047022481622031907249133326162131130852372045113039668624906065546984584659567155598823207647313920 : Int) = (47857692164622509440337746991386247893961860742996005058154326120221688279247422351990903932557098492171592437157982725800540728695372093499571652468561272429 : Int) * 927440590791364786081589349489954302600155814832421442664627047022481622031907249133326162131130852372045113039668624906065546984584659567155598823207647313920 * 1157737884538 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogP6) / ((1 : Rat) - (q11EdgeS001G024082F00LogY ^ 2))))) + ((q11EdgeS001G024082F00LogUp - q11EdgeS001G024082F00LogDown) / q11EdgeS001G024082F00LogDown)) = N3.frac (47857692164622509440337746991386247893961860742996005058154326120221688279247422351990903932557098492171592437157982725800540728695372093499571652468561272429) (927440590791364786081589349489954302600155814832421442664627047022481622031907249133326162131130852372045113039668624906065546984584659567155598823207647313920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G024082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (927440590791364786081589349489954302600155814832421442664627047022481622031907249133326162131130852372045113039668624906065546984584659567155598823207647313920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (88447627143036345108183798741336279163375455363504547373259262754676973536673283494312874043572507130817900947539198389631800363977876621928748972244992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((47857692164622509440337746991386247893961860742996005058154326120221688279247422351990903932557098492171592437157982725800540728695372093499571652468561272429 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 927440590791364786081589349489954302600155814832421442664627047022481622031907249133326162131130852372045113039668624906065546984584659567155598823207647313920) * (88447627143036345108183798741336279163375455363504547373259262754676973536673283494312874043572507130817900947539198389631800363977876621928748972244992000000000000000000000 : Int) = (188485735330226511444478883687712652368789031976171039651466799917161073852987278364141732720443545404462931967828104916907114137163430644800125667730623850088111543671632093 : Int) * 927440590791364786081589349489954302600155814832421442664627047022481622031907249133326162131130852372045113039668624906065546984584659567155598823207647313920 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogP6) / ((1 : Rat) - (q11EdgeS001G024082F00LogY ^ 2))))) + ((q11EdgeS001G024082F00LogUp - q11EdgeS001G024082F00LogDown) / q11EdgeS001G024082F00LogDown)) + ((q11EdgeS001G024082F00LogK : Rat) * L2.hi)) = N3.frac (188485735330226511444478883687712652368789031976171039651466799917161073852987278364141732720443545404462931967828104916907114137163430644800125667730623850088111543671632093) (88447627143036345108183798741336279163375455363504547373259262754676973536673283494312874043572507130817900947539198389631800363977876621928748972244992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (88447627143036345108183798741336279163375455363504547373259262754676973536673283494312874043572507130817900947539198389631800363977876621928748972244992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2343107038137 : Int) * 88447627143036345108183798741336279163375455363504547373259262754676973536673283494312874043572507130817900947539198389631800363977876621928748972244992000000000000000000000 ≤ (188485735330150114507357718610230175989601860110423673486472586247610036312964091728694509758015898702178505588250571753643578311371635012840900100323145846861691446657240867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44047341039368009630191628361241316104585660028691872198859708431950831436310207247252780625770633168481611573929807238474745241366782808557769040692479650759179612079521792 rfl
  have hInt114 : (188485735330150114507357718610230175989601860110423673486472586247610036312964091728694509758015898702178505588250571753643578311371635012840900100323145846861691446657240867 : Int) * 1099511627776 < ((2343107038137 : Int)+1) * 88447627143036345108183798741336279163375455363504547373259262754676973536673283494312874043572507130817900947539198389631800363977876621928748972244992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44400286103668335477992170380094963058789795334812675174399554322726142100363076247060093417801873962336289373609391151157055122611093813370979931552512349240820387920478207 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogP6) / ((1 : Rat) - (q11EdgeS001G024082F00LogY ^ 2))))) + ((q11EdgeS001G024082F00LogK : Rat) * L2.lo))) = N3.frac (2343107038137) 1099511627776 := root129_rdn_cert (2343107038137 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (88447627143036345108183798741336279163375455363504547373259262754676973536673283494312874043572507130817900947539198389631800363977876621928748972244992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2343107038139 : Int)-1) * 88447627143036345108183798741336279163375455363504547373259262754676973536673283494312874043572507130817900947539198389631800363977876621928748972244992000000000000000000000 < (188485735330226511444478883687712652368789031976171039651466799917161073852987278364141732720443545404462931967828104916907114137163430644800125667730623850088111543671632093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39599034587524598206370597415462982826967715522681786254811898417850544222861744910566620835986232381391642164903249130472524238803617867182371670842828408252314209031815167 rfl
  have hInt118 : (188485735330226511444478883687712652368789031976171039651466799917161073852987278364141732720443545404462931967828104916907114137163430644800125667730623850088111543671632093 : Int) * 1099511627776 ≤ (2343107038139 : Int) * 88447627143036345108183798741336279163375455363504547373259262754676973536673283494312874043572507130817900947539198389631800363977876621928748972244992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48848592555511746901813201325873296336407739840822761118447364336826429313811538583746253207586274749426258782635949259159276125174258754746377301402163591747685790968184832 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogP6) / ((1 : Rat) - (q11EdgeS001G024082F00LogY ^ 2))))) + ((q11EdgeS001G024082F00LogUp - q11EdgeS001G024082F00LogDown) / q11EdgeS001G024082F00LogDown)) + ((q11EdgeS001G024082F00LogK : Rat) * L2.hi))) = N3.frac (2343107038139) 1099511627776 := root129_rup_cert (2343107038139 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G024082F00LogPositive.lo = N3.frac (2343107038137) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G024082F00LogPositive.hi = N3.frac (2343107038139) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2343107038137 : Int) * 1099511627776 = (2343107038137 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogP6) / ((1 : Rat) - (q11EdgeS001G024082F00LogY ^ 2))))) + ((q11EdgeS001G024082F00LogK : Rat) * L2.lo))) = q11EdgeS001G024082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2343107038139 : Int) * 1099511627776 = (2343107038139 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G024082F00LogY * q11EdgeS001G024082F00LogP6) / ((1 : Rat) - (q11EdgeS001G024082F00LogY ^ 2))))) + ((q11EdgeS001G024082F00LogUp - q11EdgeS001G024082F00LogDown) / q11EdgeS001G024082F00LogDown)) + ((q11EdgeS001G024082F00LogK : Rat) * L2.hi))) = q11EdgeS001G024082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G024082F00LogValue : QI := ⟨((2343107038137 : Rat) / 1099511627776), ((2343107038139 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G024082F00LogValue_exact : logI q11EdgeS001G024082F00LogArgument = q11EdgeS001G024082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G024082F00LogArgument q11EdgeS001G024082F00LogK q11EdgeS001G024082F00LogPositive q11EdgeS001G024082F00LogValue q11EdgeS001G024082F00LogK_exact q11EdgeS001G024082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F00LogArgument = N3.frac (13226564552641306448777334353609210845838041) (1570169910151305226732974699985476025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570169910151305226732974699985476025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570169910151305226732974699985476024999999 rfl
  have hInt7 : (0 : Int) * 1570169910151305226732974699985476025000000 < (13226564552641306448777334353609210845838041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13226564552641306448777334353609210845838040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G024082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082F00LogPositive.lo = N3.frac (2343107038137) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G024082F00LogPositive.hi = N3.frac (2343107038139) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G024082F00LogValue.lo = N3.frac (2343107038137) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G024082F00LogValue.hi = N3.frac (2343107038139) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2343107038137 : Int) * 1099511627776 = (2343107038137 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G024082F00LogPositive.lo = q11EdgeS001G024082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2343107038139 : Int) * 1099511627776 = (2343107038139 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G024082F00LogPositive.hi = q11EdgeS001G024082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G024082F00AtanMagnitude : Rat := ((3634071860067359763429 : Rat) / 141726033275000000000)
def q11EdgeS001G024082F00AtanReduced : Rat := ((141726033275000000000 : Rat) / 3634071860067359763429)
def q11EdgeS001G024082F00AtanRatio : Rat := ((141726033275000000000 : Rat) / 3634071860067359763429)
def q11EdgeS001G024082F00AtanDown : Rat := ((42880115623 : Rat) / 1099511627776)
def q11EdgeS001G024082F00AtanUp : Rat := ((5360014453 : Rat) / 137438953472)
def q11EdgeS001G024082F00AtanIndex : Nat := 0
theorem q11EdgeS001G024082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G024082F00AtanArgument = q11EdgeS001G024082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G024082F00AtanArgument = N3.frac (3634071860067359763429) (141726033275000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt5 : (0 : Int) * 141726033275000000000 ≤ (3634071860067359763429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3634071860067359763429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G024082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G024082F00AtanMagnitude = N3.frac (3634071860067359763429) (141726033275000000000) := rfl
  have hInt8 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3634071860067359763429 : Int) * 141726033275000000000 = (3634071860067359763429 : Int) * 141726033275000000000 := rfl
  have hBridge11 : q11EdgeS001G024082F00AtanArgument = q11EdgeS001G024082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G024082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G024082F00AtanMagnitude = q11EdgeS001G024082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G024082F00AtanMagnitude = N3.frac (3634071860067359763429) (141726033275000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt5 : (1 : Int) * 141726033275000000000 < (3634071860067359763429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3492345826792359763428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G024082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3634071860067359763429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3634071860067359763429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 141726033275000000000 * (3634071860067359763429 : Int) = (141726033275000000000 : Int) * 1 * (3634071860067359763429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G024082F00AtanMagnitude) = N3.frac (141726033275000000000) (3634071860067359763429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G024082F00AtanReduced = N3.frac (141726033275000000000) (3634071860067359763429) := rfl
  have hInt14 : (3634071860067359763429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3634071860067359763429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (141726033275000000000 : Int) * 3634071860067359763429 = (141726033275000000000 : Int) * 3634071860067359763429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G024082F00AtanMagnitude) = q11EdgeS001G024082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G024082F00AtanIndex_exact : atIdx q11EdgeS001G024082F00AtanReduced = q11EdgeS001G024082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G024082F00AtanReduced = N3.frac (141726033275000000000) (3634071860067359763429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3634071860067359763429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3634071860067359763428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (141726033275000000000 : Int) * 8 < (1 : Int) * 3634071860067359763429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500263593867359763428 rfl
  have hBridge13 : q11EdgeS001G024082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G024082F00AtanIndex]
theorem q11EdgeS001G024082F00AtanRatio_exact : (q11EdgeS001G024082F00AtanReduced - (q11EdgeS001G024082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G024082F00AtanReduced * ((q11EdgeS001G024082F00AtanIndex : Rat) / 4)) = q11EdgeS001G024082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G024082F00AtanReduced = N3.frac (141726033275000000000) (3634071860067359763429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G024082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G024082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G024082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G024082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3634071860067359763429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3634071860067359763429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((141726033275000000000 : Int) * 1 - (0 : Int) * 3634071860067359763429) * (3634071860067359763429 : Int) = (141726033275000000000 : Int) * 3634071860067359763429 * 1 := rfl
  have hBridge16 : (q11EdgeS001G024082F00AtanReduced - ((q11EdgeS001G024082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (141726033275000000000) (3634071860067359763429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3634071860067359763429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141726033275000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3634071860067359763429 * 1 := rfl
  have hBridge22 : (q11EdgeS001G024082F00AtanReduced * ((q11EdgeS001G024082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G024082F00AtanReduced * ((q11EdgeS001G024082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3634071860067359763429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3634071860067359763429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (141726033275000000000 : Int) * 1 * (3634071860067359763429 : Int) = (141726033275000000000 : Int) * 3634071860067359763429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082F00AtanReduced - ((q11EdgeS001G024082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082F00AtanReduced * ((q11EdgeS001G024082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (141726033275000000000) (3634071860067359763429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G024082F00AtanRatio = N3.frac (141726033275000000000) (3634071860067359763429) := rfl
  have hInt35 : (3634071860067359763429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3634071860067359763429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (141726033275000000000 : Int) * 3634071860067359763429 = (141726033275000000000 : Int) * 3634071860067359763429 := rfl
  have hBridge38 : ((q11EdgeS001G024082F00AtanReduced - ((q11EdgeS001G024082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082F00AtanReduced * ((q11EdgeS001G024082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G024082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G024082F00AtanDown_exact : rdn q11EdgeS001G024082F00AtanRatio = q11EdgeS001G024082F00AtanDown := by
  have hBridge1 : q11EdgeS001G024082F00AtanRatio = N3.frac (141726033275000000000) (3634071860067359763429) := rfl
  have hInt2 : 0 < (3634071860067359763429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (42880115623 : Int) * 3634071860067359763429 ≤ (141726033275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2451727022226553048733 rfl
  have hInt4 : (141726033275000000000 : Int) * 1099511627776 < ((42880115623 : Int)+1) * 3634071860067359763429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1182344837840806714695 rfl
  have hBridge5 : (rdn q11EdgeS001G024082F00AtanRatio) = N3.frac (42880115623) 1099511627776 := root129_rdn_cert (42880115623 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082F00AtanDown = N3.frac (42880115623) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42880115623 : Int) * 1099511627776 = (42880115623 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G024082F00AtanRatio) = q11EdgeS001G024082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G024082F00AtanUp_exact : rup q11EdgeS001G024082F00AtanRatio = q11EdgeS001G024082F00AtanUp := by
  have hBridge1 : q11EdgeS001G024082F00AtanRatio = N3.frac (141726033275000000000) (3634071860067359763429) := rfl
  have hInt2 : 0 < (3634071860067359763429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((42880115624 : Int)-1) * 3634071860067359763429 < (141726033275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2451727022226553048732 rfl
  have hInt4 : (141726033275000000000 : Int) * 1099511627776 ≤ (42880115624 : Int) * 3634071860067359763429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1182344837840806714696 rfl
  have hBridge5 : (rup q11EdgeS001G024082F00AtanRatio) = N3.frac (42880115624) 1099511627776 := root129_rup_cert (42880115624 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082F00AtanUp = N3.frac (5360014453) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42880115624 : Int) * 137438953472 = (5360014453 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G024082F00AtanRatio) = q11EdgeS001G024082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G024082F00AtanH0 : Rat := ((8942963759544792019517257779967827561494959930172277877115350210636284923818498454194864192596250850323190120063669578150453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G024082F00AtanH1 : Rat := ((2464816113879213609830396419558539770860999362558622144373752725732008380681742870481968420282747003 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G024082F00AtanH2 : Rat := ((1223096389159163558832272746095483748837063518468178256848157588718685139413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G024082F00AtanH3 : Rat := ((144517715089875267071339555678509668471246750312799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G024082F00AtanH4 : Rat := ((13281635676918344283664775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G024082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082F00AtanP1 : Rat := ((1838704315841848678129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G024082F00AtanP2 : Rat := ((3380833561095440819814386050137544642940641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G024082F00AtanP3 : Rat := ((6216353259929153426602205744832998645926080371859218917261940689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G024082F00AtanP4 : Rat := ((11430035567829279774444769247917321294856790932706468067795054545717768424075849490881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G024082F00AtanP5 : Rat := ((21016455728793532238358357041383327694372195213378029557722332464113240998514970291489437243845927489641649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G024082F00AtanP6 : Rat := ((38643047852231812945002604047128887624989930323946998526895829553568834961540779731824271829089302632679012917310240550553794721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G024082F00AtanH6_exact : hsum (-q11EdgeS001G024082F00AtanDown ^ 2) 6 0 = q11EdgeS001G024082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G024082F00AtanDown = N3.frac (42880115623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42880115623 : Int) * (42880115623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1838704315841848678129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F00AtanDown ^ 2) = (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) := pow_two q11EdgeS001G024082F00AtanDown
  have hBridge8 : (q11EdgeS001G024082F00AtanDown ^ 2) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F00AtanDown ^ 2)) = N3.frac (-1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G024082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G024082F00AtanH5_exact : hsum (-q11EdgeS001G024082F00AtanDown ^ 2) 5 1 = q11EdgeS001G024082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G024082F00AtanDown = N3.frac (42880115623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42880115623 : Int) * (42880115623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1838704315841848678129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F00AtanDown ^ 2) = (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) := pow_two q11EdgeS001G024082F00AtanDown
  have hBridge8 : (q11EdgeS001G024082F00AtanDown ^ 2) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F00AtanDown ^ 2)) = N3.frac (-1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1838704315841848678129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F00AtanDown ^ 2)) * q11EdgeS001G024082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082F00AtanDown ^ 2)) * q11EdgeS001G024082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082F00AtanDown ^ 2)) * q11EdgeS001G024082F00AtanH6)) = q11EdgeS001G024082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F00AtanDown ^ 2) 5 0 q11EdgeS001G024082F00AtanH6 q11EdgeS001G024082F00AtanH5 q11EdgeS001G024082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d6d89f5268e30e3c : q11EdgeS001G024082F00AtanH4 = N3.frac (13281635676918344283664775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G024082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F00AtanH4_exact : hsum (-q11EdgeS001G024082F00AtanDown ^ 2) 4 2 = q11EdgeS001G024082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G024082F00AtanDown = N3.frac (42880115623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42880115623 : Int) * (42880115623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1838704315841848678129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F00AtanDown ^ 2) = (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) := pow_two q11EdgeS001G024082F00AtanDown
  have hBridge8 : (q11EdgeS001G024082F00AtanDown ^ 2) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F00AtanDown ^ 2)) = N3.frac (-1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F00AtanH4 = N3.frac (13281635676918344283664775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d6d89f5268e30e3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1838704315841848678129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1838704315841848678129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F00AtanDown ^ 2)) * q11EdgeS001G024082F00AtanH5) = N3.frac (-1838704315841848678129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1838704315841848678129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13281635676918344283664775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082F00AtanDown ^ 2)) * q11EdgeS001G024082F00AtanH5)) = N3.frac (13281635676918344283664775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13281635676918344283664775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13281635676918344283664775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082F00AtanDown ^ 2)) * q11EdgeS001G024082F00AtanH5)) = q11EdgeS001G024082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F00AtanDown ^ 2) 4 1 q11EdgeS001G024082F00AtanH5 q11EdgeS001G024082F00AtanH4 q11EdgeS001G024082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b316b39d1c17f0e9 : q11EdgeS001G024082F00AtanH3 = N3.frac (144517715089875267071339555678509668471246750312799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G024082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F00AtanH3_exact : hsum (-q11EdgeS001G024082F00AtanDown ^ 2) 3 3 = q11EdgeS001G024082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G024082F00AtanDown = N3.frac (42880115623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42880115623 : Int) * (42880115623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1838704315841848678129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F00AtanDown ^ 2) = (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) := pow_two q11EdgeS001G024082F00AtanDown
  have hBridge8 : (q11EdgeS001G024082F00AtanDown ^ 2) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F00AtanDown ^ 2)) = N3.frac (-1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F00AtanH3 = N3.frac (144517715089875267071339555678509668471246750312799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b316b39d1c17f0e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F00AtanH4 = N3.frac (13281635676918344283664775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d6d89f5268e30e3c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1838704315841848678129 : Int) * (13281635676918344283664775 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-24421000840588832975034680057478639241510205975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F00AtanDown ^ 2)) * q11EdgeS001G024082F00AtanH4) = N3.frac (-24421000840588832975034680057478639241510205975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-24421000840588832975034680057478639241510205975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144517715089875267071339555678509668471246750312799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082F00AtanDown ^ 2)) * q11EdgeS001G024082F00AtanH4)) = N3.frac (144517715089875267071339555678509668471246750312799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144517715089875267071339555678509668471246750312799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144517715089875267071339555678509668471246750312799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082F00AtanDown ^ 2)) * q11EdgeS001G024082F00AtanH4)) = q11EdgeS001G024082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F00AtanDown ^ 2) 3 2 q11EdgeS001G024082F00AtanH4 q11EdgeS001G024082F00AtanH3 q11EdgeS001G024082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_273916dde8f10690 : q11EdgeS001G024082F00AtanH2 = N3.frac (1223096389159163558832272746095483748837063518468178256848157588718685139413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G024082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F00AtanH2_exact : hsum (-q11EdgeS001G024082F00AtanDown ^ 2) 2 4 = q11EdgeS001G024082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G024082F00AtanDown = N3.frac (42880115623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42880115623 : Int) * (42880115623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1838704315841848678129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F00AtanDown ^ 2) = (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) := pow_two q11EdgeS001G024082F00AtanDown
  have hBridge8 : (q11EdgeS001G024082F00AtanDown ^ 2) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F00AtanDown ^ 2)) = N3.frac (-1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F00AtanH2 = N3.frac (1223096389159163558832272746095483748837063518468178256848157588718685139413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_273916dde8f10690
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F00AtanH3 = N3.frac (144517715089875267071339555678509668471246750312799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b316b39d1c17f0e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1838704315841848678129 : Int) * (144517715089875267071339555678509668471246750312799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-265725346451356313790484383871756526276564413325136226023101755420073071 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F00AtanDown ^ 2)) * q11EdgeS001G024082F00AtanH3) = N3.frac (-265725346451356313790484383871756526276564413325136226023101755420073071) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-265725346451356313790484383871756526276564413325136226023101755420073071 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223096389159163558832272746095483748837063518468178256848157588718685139413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082F00AtanDown ^ 2)) * q11EdgeS001G024082F00AtanH3)) = N3.frac (1223096389159163558832272746095483748837063518468178256848157588718685139413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223096389159163558832272746095483748837063518468178256848157588718685139413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223096389159163558832272746095483748837063518468178256848157588718685139413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082F00AtanDown ^ 2)) * q11EdgeS001G024082F00AtanH3)) = q11EdgeS001G024082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F00AtanDown ^ 2) 2 3 q11EdgeS001G024082F00AtanH3 q11EdgeS001G024082F00AtanH2 q11EdgeS001G024082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3a846ec63afaa736 : q11EdgeS001G024082F00AtanH1 = N3.frac (2464816113879213609830396419558539770860999362558622144373752725732008380681742870481968420282747003) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G024082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F00AtanH1_exact : hsum (-q11EdgeS001G024082F00AtanDown ^ 2) 1 5 = q11EdgeS001G024082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G024082F00AtanDown = N3.frac (42880115623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42880115623 : Int) * (42880115623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1838704315841848678129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F00AtanDown ^ 2) = (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) := pow_two q11EdgeS001G024082F00AtanDown
  have hBridge8 : (q11EdgeS001G024082F00AtanDown ^ 2) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F00AtanDown ^ 2)) = N3.frac (-1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F00AtanH1 = N3.frac (2464816113879213609830396419558539770860999362558622144373752725732008380681742870481968420282747003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3a846ec63afaa736
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F00AtanH2 = N3.frac (1223096389159163558832272746095483748837063518468178256848157588718685139413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_273916dde8f10690
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1838704315841848678129 : Int) * (1223096389159163558832272746095483748837063518468178256848157588718685139413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2248912609437535335853651067292921505124360763311804915080331302655402594896964794552790128998277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F00AtanDown ^ 2)) * q11EdgeS001G024082F00AtanH2) = N3.frac (-2248912609437535335853651067292921505124360763311804915080331302655402594896964794552790128998277) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2248912609437535335853651067292921505124360763311804915080331302655402594896964794552790128998277 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464816113879213609830396419558539770860999362558622144373752725732008380681742870481968420282747003 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082F00AtanDown ^ 2)) * q11EdgeS001G024082F00AtanH2)) = N3.frac (2464816113879213609830396419558539770860999362558622144373752725732008380681742870481968420282747003) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464816113879213609830396419558539770860999362558622144373752725732008380681742870481968420282747003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464816113879213609830396419558539770860999362558622144373752725732008380681742870481968420282747003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082F00AtanDown ^ 2)) * q11EdgeS001G024082F00AtanH2)) = q11EdgeS001G024082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F00AtanDown ^ 2) 1 4 q11EdgeS001G024082F00AtanH2 q11EdgeS001G024082F00AtanH1 q11EdgeS001G024082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_85b80037e20c5cec : q11EdgeS001G024082F00AtanH0 = N3.frac (8942963759544792019517257779967827561494959930172277877115350210636284923818498454194864192596250850323190120063669578150453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G024082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F00AtanH0_exact : hsum (-q11EdgeS001G024082F00AtanDown ^ 2) 0 6 = q11EdgeS001G024082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G024082F00AtanDown = N3.frac (42880115623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42880115623 : Int) * (42880115623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1838704315841848678129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F00AtanDown ^ 2) = (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) := pow_two q11EdgeS001G024082F00AtanDown
  have hBridge8 : (q11EdgeS001G024082F00AtanDown ^ 2) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F00AtanDown ^ 2)) = N3.frac (-1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F00AtanH0 = N3.frac (8942963759544792019517257779967827561494959930172277877115350210636284923818498454194864192596250850323190120063669578150453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_85b80037e20c5cec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F00AtanH1 = N3.frac (2464816113879213609830396419558539770860999362558622144373752725732008380681742870481968420282747003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3a846ec63afaa736
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1838704315841848678129 : Int) * (2464816113879213609830396419558539770860999362558622144373752725732008380681742870481968420282747003 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4532068026346243640502151022608583057470641980981594842884459777059086469856285196856956519426735602214370821900486397387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F00AtanDown ^ 2)) * q11EdgeS001G024082F00AtanH1) = N3.frac (-4532068026346243640502151022608583057470641980981594842884459777059086469856285196856956519426735602214370821900486397387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4532068026346243640502151022608583057470641980981594842884459777059086469856285196856956519426735602214370821900486397387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942963759544792019517257779967827561494959930172277877115350210636284923818498454194864192596250850323190120063669578150453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082F00AtanDown ^ 2)) * q11EdgeS001G024082F00AtanH1)) = N3.frac (8942963759544792019517257779967827561494959930172277877115350210636284923818498454194864192596250850323190120063669578150453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942963759544792019517257779967827561494959930172277877115350210636284923818498454194864192596250850323190120063669578150453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942963759544792019517257779967827561494959930172277877115350210636284923818498454194864192596250850323190120063669578150453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082F00AtanDown ^ 2)) * q11EdgeS001G024082F00AtanH1)) = q11EdgeS001G024082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F00AtanDown ^ 2) 0 5 q11EdgeS001G024082F00AtanH1 q11EdgeS001G024082F00AtanH0 q11EdgeS001G024082F00AtanH1_exact hBridge33
theorem q11EdgeS001G024082F00AtanP0_exact : (q11EdgeS001G024082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G024082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G024082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_da4f62a7c2500cde : q11EdgeS001G024082F00AtanP1 = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G024082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F00AtanP1_exact : (q11EdgeS001G024082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G024082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G024082F00AtanP1 = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_da4f62a7c2500cde
  have hBridge2 : q11EdgeS001G024082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082F00AtanDown = N3.frac (42880115623) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42880115623 : Int) * (42880115623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1838704315841848678129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F00AtanDown ^ 2) = (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) := pow_two q11EdgeS001G024082F00AtanDown
  have hBridge10 : (q11EdgeS001G024082F00AtanDown ^ 2) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1838704315841848678129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1838704315841848678129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F00AtanP0 * (q11EdgeS001G024082F00AtanDown ^ 2)) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1838704315841848678129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1838704315841848678129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F00AtanP0 * (q11EdgeS001G024082F00AtanDown ^ 2)) = q11EdgeS001G024082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F00AtanDown ^ 2) 0 q11EdgeS001G024082F00AtanP0 q11EdgeS001G024082F00AtanP1 q11EdgeS001G024082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c0cd1115c03c5193 : q11EdgeS001G024082F00AtanP2 = N3.frac (3380833561095440819814386050137544642940641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G024082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F00AtanP2_exact : (q11EdgeS001G024082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G024082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G024082F00AtanP2 = N3.frac (3380833561095440819814386050137544642940641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c0cd1115c03c5193
  have hBridge2 : q11EdgeS001G024082F00AtanP1 = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_da4f62a7c2500cde
  have hBridge3 : q11EdgeS001G024082F00AtanDown = N3.frac (42880115623) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42880115623 : Int) * (42880115623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1838704315841848678129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F00AtanDown ^ 2) = (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) := pow_two q11EdgeS001G024082F00AtanDown
  have hBridge10 : (q11EdgeS001G024082F00AtanDown ^ 2) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1838704315841848678129 : Int) * (1838704315841848678129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3380833561095440819814386050137544642940641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F00AtanP1 * (q11EdgeS001G024082F00AtanDown ^ 2)) = N3.frac (3380833561095440819814386050137544642940641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3380833561095440819814386050137544642940641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3380833561095440819814386050137544642940641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F00AtanP1 * (q11EdgeS001G024082F00AtanDown ^ 2)) = q11EdgeS001G024082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F00AtanDown ^ 2) 1 q11EdgeS001G024082F00AtanP1 q11EdgeS001G024082F00AtanP2 q11EdgeS001G024082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0d7d78a42d31f332 : q11EdgeS001G024082F00AtanP3 = N3.frac (6216353259929153426602205744832998645926080371859218917261940689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G024082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F00AtanP3_exact : (q11EdgeS001G024082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G024082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G024082F00AtanP3 = N3.frac (6216353259929153426602205744832998645926080371859218917261940689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0d7d78a42d31f332
  have hBridge2 : q11EdgeS001G024082F00AtanP2 = N3.frac (3380833561095440819814386050137544642940641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c0cd1115c03c5193
  have hBridge3 : q11EdgeS001G024082F00AtanDown = N3.frac (42880115623) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42880115623 : Int) * (42880115623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1838704315841848678129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F00AtanDown ^ 2) = (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) := pow_two q11EdgeS001G024082F00AtanDown
  have hBridge10 : (q11EdgeS001G024082F00AtanDown ^ 2) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3380833561095440819814386050137544642940641 : Int) * (1838704315841848678129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6216353259929153426602205744832998645926080371859218917261940689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F00AtanP2 * (q11EdgeS001G024082F00AtanDown ^ 2)) = N3.frac (6216353259929153426602205744832998645926080371859218917261940689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6216353259929153426602205744832998645926080371859218917261940689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6216353259929153426602205744832998645926080371859218917261940689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F00AtanP2 * (q11EdgeS001G024082F00AtanDown ^ 2)) = q11EdgeS001G024082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F00AtanDown ^ 2) 2 q11EdgeS001G024082F00AtanP2 q11EdgeS001G024082F00AtanP3 q11EdgeS001G024082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8f92acbc97807971 : q11EdgeS001G024082F00AtanP4 = N3.frac (11430035567829279774444769247917321294856790932706468067795054545717768424075849490881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G024082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F00AtanP4_exact : (q11EdgeS001G024082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G024082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G024082F00AtanP4 = N3.frac (11430035567829279774444769247917321294856790932706468067795054545717768424075849490881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8f92acbc97807971
  have hBridge2 : q11EdgeS001G024082F00AtanP3 = N3.frac (6216353259929153426602205744832998645926080371859218917261940689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0d7d78a42d31f332
  have hBridge3 : q11EdgeS001G024082F00AtanDown = N3.frac (42880115623) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42880115623 : Int) * (42880115623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1838704315841848678129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F00AtanDown ^ 2) = (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) := pow_two q11EdgeS001G024082F00AtanDown
  have hBridge10 : (q11EdgeS001G024082F00AtanDown ^ 2) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6216353259929153426602205744832998645926080371859218917261940689 : Int) * (1838704315841848678129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11430035567829279774444769247917321294856790932706468067795054545717768424075849490881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F00AtanP3 * (q11EdgeS001G024082F00AtanDown ^ 2)) = N3.frac (11430035567829279774444769247917321294856790932706468067795054545717768424075849490881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11430035567829279774444769247917321294856790932706468067795054545717768424075849490881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11430035567829279774444769247917321294856790932706468067795054545717768424075849490881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F00AtanP3 * (q11EdgeS001G024082F00AtanDown ^ 2)) = q11EdgeS001G024082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F00AtanDown ^ 2) 3 q11EdgeS001G024082F00AtanP3 q11EdgeS001G024082F00AtanP4 q11EdgeS001G024082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d20cce5cf0ca0320 : q11EdgeS001G024082F00AtanP5 = N3.frac (21016455728793532238358357041383327694372195213378029557722332464113240998514970291489437243845927489641649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G024082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F00AtanP5_exact : (q11EdgeS001G024082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G024082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G024082F00AtanP5 = N3.frac (21016455728793532238358357041383327694372195213378029557722332464113240998514970291489437243845927489641649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d20cce5cf0ca0320
  have hBridge2 : q11EdgeS001G024082F00AtanP4 = N3.frac (11430035567829279774444769247917321294856790932706468067795054545717768424075849490881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8f92acbc97807971
  have hBridge3 : q11EdgeS001G024082F00AtanDown = N3.frac (42880115623) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42880115623 : Int) * (42880115623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1838704315841848678129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F00AtanDown ^ 2) = (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) := pow_two q11EdgeS001G024082F00AtanDown
  have hBridge10 : (q11EdgeS001G024082F00AtanDown ^ 2) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11430035567829279774444769247917321294856790932706468067795054545717768424075849490881 : Int) * (1838704315841848678129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (21016455728793532238358357041383327694372195213378029557722332464113240998514970291489437243845927489641649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F00AtanP4 * (q11EdgeS001G024082F00AtanDown ^ 2)) = N3.frac (21016455728793532238358357041383327694372195213378029557722332464113240998514970291489437243845927489641649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21016455728793532238358357041383327694372195213378029557722332464113240998514970291489437243845927489641649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (21016455728793532238358357041383327694372195213378029557722332464113240998514970291489437243845927489641649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F00AtanP4 * (q11EdgeS001G024082F00AtanDown ^ 2)) = q11EdgeS001G024082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F00AtanDown ^ 2) 4 q11EdgeS001G024082F00AtanP4 q11EdgeS001G024082F00AtanP5 q11EdgeS001G024082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_485f58afd3b1117f : q11EdgeS001G024082F00AtanP6 = N3.frac (38643047852231812945002604047128887624989930323946998526895829553568834961540779731824271829089302632679012917310240550553794721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G024082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F00AtanP6_exact : (q11EdgeS001G024082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G024082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G024082F00AtanP6 = N3.frac (38643047852231812945002604047128887624989930323946998526895829553568834961540779731824271829089302632679012917310240550553794721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_485f58afd3b1117f
  have hBridge2 : q11EdgeS001G024082F00AtanP5 = N3.frac (21016455728793532238358357041383327694372195213378029557722332464113240998514970291489437243845927489641649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d20cce5cf0ca0320
  have hBridge3 : q11EdgeS001G024082F00AtanDown = N3.frac (42880115623) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42880115623 : Int) * (42880115623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1838704315841848678129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F00AtanDown ^ 2) = (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanDown) := pow_two q11EdgeS001G024082F00AtanDown
  have hBridge10 : (q11EdgeS001G024082F00AtanDown ^ 2) = N3.frac (1838704315841848678129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21016455728793532238358357041383327694372195213378029557722332464113240998514970291489437243845927489641649 : Int) * (1838704315841848678129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (38643047852231812945002604047128887624989930323946998526895829553568834961540779731824271829089302632679012917310240550553794721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F00AtanP5 * (q11EdgeS001G024082F00AtanDown ^ 2)) = N3.frac (38643047852231812945002604047128887624989930323946998526895829553568834961540779731824271829089302632679012917310240550553794721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38643047852231812945002604047128887624989930323946998526895829553568834961540779731824271829089302632679012917310240550553794721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (38643047852231812945002604047128887624989930323946998526895829553568834961540779731824271829089302632679012917310240550553794721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F00AtanP5 * (q11EdgeS001G024082F00AtanDown ^ 2)) = q11EdgeS001G024082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F00AtanDown ^ 2) 5 q11EdgeS001G024082F00AtanP5 q11EdgeS001G024082F00AtanP6 q11EdgeS001G024082F00AtanP5_exact hBridge19
def q11EdgeS001G024082F00AtanSeries : QI := ⟨((6026711802267912018589992433127042973123743060913877687069803052725332348492492879887054248042436655852318778934274818771837273712191414589651817506297092934977 : Rat) / (45045 * 2 ^ 520)), ((6026711802408531193522113537496363187066471462084756177228735268371601791659547406339568150401850458657097756406646995238481633969148283734076325940876025361087 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G024082F00AtanShifted : QI := ⟨((6026711802267912018589992433127042973123743060913877687069803052725332348492492879887054248042436655852318778934274818771837273712191414589651817506297092934977 : Rat) / (45045 * 2 ^ 520)), ((6026711802408531193522113537496363187066471462084756177228735268371601791659547406339568150401850458657097756406646995238481633969148283734076325940876025361087 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G024082F00AtanPositive : QI := ⟨((4517324190525310689829087104450788828595464667528726235321210043742352681331715198412278132472071081849438450595256825790491551672551958713568041269714458681886700285540530557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4517324190527992787754372122053152004950275910679579046826311943812231401111349455590585587231664708729596507331370569144125911816662257008973045929523514448515985959844218499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G024082F00AtanValue : QI := ⟨((842125215053 : Rat) / 549755813888), ((421062607527 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_ec65249cd508707f : q11EdgeS001G024082F00AtanSeries.lo = N3.frac (6026711802267912018589992433127042973123743060913877687069803052725332348492492879887054248042436655852318778934274818771837273712191414589651817506297092934977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_064e09eac5e5af98 : q11EdgeS001G024082F00AtanSeries.hi = N3.frac (6026711802408531193522113537496363187066471462084756177228735268371601791659547406339568150401850458657097756406646995238481633969148283734076325940876025361087) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F00AtanSeries_exact : atser q11EdgeS001G024082F00AtanRatio = q11EdgeS001G024082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G024082F00AtanRatio q11EdgeS001G024082F00AtanDown q11EdgeS001G024082F00AtanUp q11EdgeS001G024082F00AtanH0 q11EdgeS001G024082F00AtanP6 q11EdgeS001G024082F00AtanSeries
    q11EdgeS001G024082F00AtanDown_exact q11EdgeS001G024082F00AtanUp_exact q11EdgeS001G024082F00AtanH0_exact q11EdgeS001G024082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F00AtanDown = N3.frac (42880115623) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G024082F00AtanUp = N3.frac (5360014453) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G024082F00AtanH0 = N3.frac (8942963759544792019517257779967827561494959930172277877115350210636284923818498454194864192596250850323190120063669578150453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_85b80037e20c5cec
  have hBridge7 : q11EdgeS001G024082F00AtanP6 = N3.frac (38643047852231812945002604047128887624989930323946998526895829553568834961540779731824271829089302632679012917310240550553794721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_485f58afd3b1117f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (42880115623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42880115623 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G024082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (42880115623 : Int) * (8942963759544792019517257779967827561494959930172277877115350210636284923818498454194864192596250850323190120063669578150453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (383475320021579451644387686248916739057030024537539281679991202740221301932508960382122545951309777018170459266541403632759059129827219 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanH0) = N3.frac (383475320021579451644387686248916739057030024537539281679991202740221301932508960382122545951309777018170459266541403632759059129827219) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (42880115623 : Int) * (38643047852231812945002604047128887624989930323946998526895829553568834961540779731824271829089302632679012917310240550553794721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1657018359928821957680619801576974442542942076501561142557103846533532115440273393130199708749130991681714372139773652969689894317887026183 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanP6) = N3.frac (1657018359928821957680619801576974442542942076501561142557103846533532115440273393130199708749130991681714372139773652969689894317887026183) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1657018359928821957680619801576974442542942076501561142557103846533532115440273393130199708749130991681714372139773652969689894317887026183 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1657018359928821957680619801576974442542942076501561142557103846533532115440273393130199708749130991681714372139773652969689894317887026183 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanP6) / (13 : Rat)) = N3.frac (1657018359928821957680619801576974442542942076501561142557103846533532115440273393130199708749130991681714372139773652969689894317887026183) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((383475320021579451644387686248916739057030024537539281679991202740221301932508960382122545951309777018170459266541403632759059129827219 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1657018359928821957680619801576974442542942076501561142557103846533532115440273393130199708749130991681714372139773652969689894317887026183 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6026711802267912018589992433127042973123743060913877687069803052725332348492492879887054248042436655852318778934274818771837273712191414589651817506297092934977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanH0) - ((q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanP6) / (13 : Rat))) = N3.frac (6026711802267912018589992433127042973123743060913877687069803052725332348492492879887054248042436655852318778934274818771837273712191414589651817506297092934977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((383475320021579451644387686248916739057030024537539281679991202740221301932508960382122545951309777018170459266541403632759059129827219 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1657018359928821957680619801576974442542942076501561142557103846533532115440273393130199708749130991681714372139773652969689894317887026183 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6026711802267912030073129667433779139850438285842310573892391642881151066413222536364431808043531270244602760565752591126117872640822829669602785129254184383167 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanH0) + ((q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanP6) / (13 : Rat))) = N3.frac (6026711802267912030073129667433779139850438285842310573892391642881151066413222536364431808043531270244602760565752591126117872640822829669602785129254184383167) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5360014453 : Int) * 1099511627776 - (42880115623 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G024082F00AtanUp - q11EdgeS001G024082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6026711802267912030073129667433779139850438285842310573892391642881151066413222536364431808043531270244602760565752591126117872640822829669602785129254184383167 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6026711802408531193522113537496363187066471462084756177228735268371601791659547406339568150401850458657097756406646995238481633969148283734076325940876025361087 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanH0) + ((q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G024082F00AtanUp - q11EdgeS001G024082F00AtanDown)) = N3.frac (6026711802408531193522113537496363187066471462084756177228735268371601791659547406339568150401850458657097756406646995238481633969148283734076325940876025361087) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G024082F00AtanSeries.lo = N3.frac (6026711802267912018589992433127042973123743060913877687069803052725332348492492879887054248042436655852318778934274818771837273712191414589651817506297092934977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec65249cd508707f
  have hBridge52 : q11EdgeS001G024082F00AtanSeries.hi = N3.frac (6026711802408531193522113537496363187066471462084756177228735268371601791659547406339568150401850458657097756406646995238481633969148283734076325940876025361087) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_064e09eac5e5af98
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6026711802267912018589992433127042973123743060913877687069803052725332348492492879887054248042436655852318778934274818771837273712191414589651817506297092934977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6026711802267912018589992433127042973123743060913877687069803052725332348492492879887054248042436655852318778934274818771837273712191414589651817506297092934977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanH0) - ((q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanP6) / (13 : Rat))) = q11EdgeS001G024082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6026711802408531193522113537496363187066471462084756177228735268371601791659547406339568150401850458657097756406646995238481633969148283734076325940876025361087 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6026711802408531193522113537496363187066471462084756177228735268371601791659547406339568150401850458657097756406646995238481633969148283734076325940876025361087 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanH0) + ((q11EdgeS001G024082F00AtanDown * q11EdgeS001G024082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G024082F00AtanUp - q11EdgeS001G024082F00AtanDown)) = q11EdgeS001G024082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_81208736e2ed7353 : q11EdgeS001G024082F00AtanShifted.lo = N3.frac (6026711802267912018589992433127042973123743060913877687069803052725332348492492879887054248042436655852318778934274818771837273712191414589651817506297092934977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3097b6372a42ba9c : q11EdgeS001G024082F00AtanShifted.hi = N3.frac (6026711802408531193522113537496363187066471462084756177228735268371601791659547406339568150401850458657097756406646995238481633969148283734076325940876025361087) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F00AtanShifted_exact : atanS q11EdgeS001G024082F00AtanReduced = q11EdgeS001G024082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G024082F00AtanReduced q11EdgeS001G024082F00AtanRatio q11EdgeS001G024082F00AtanIndex q11EdgeS001G024082F00AtanSeries q11EdgeS001G024082F00AtanShifted
    q11EdgeS001G024082F00AtanIndex_exact q11EdgeS001G024082F00AtanRatio_exact q11EdgeS001G024082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F00AtanSeries.lo = N3.frac (6026711802267912018589992433127042973123743060913877687069803052725332348492492879887054248042436655852318778934274818771837273712191414589651817506297092934977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec65249cd508707f
  have hBridge5 : q11EdgeS001G024082F00AtanSeries.hi = N3.frac (6026711802408531193522113537496363187066471462084756177228735268371601791659547406339568150401850458657097756406646995238481633969148283734076325940876025361087) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_064e09eac5e5af98
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6026711802267912018589992433127042973123743060913877687069803052725332348492492879887054248042436655852318778934274818771837273712191414589651817506297092934977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6026711802267912018589992433127042973123743060913877687069803052725332348492492879887054248042436655852318778934274818771837273712191414589651817506297092934977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G024082F00AtanSeries.lo) = N3.frac (6026711802267912018589992433127042973123743060913877687069803052725332348492492879887054248042436655852318778934274818771837273712191414589651817506297092934977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6026711802408531193522113537496363187066471462084756177228735268371601791659547406339568150401850458657097756406646995238481633969148283734076325940876025361087 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6026711802408531193522113537496363187066471462084756177228735268371601791659547406339568150401850458657097756406646995238481633969148283734076325940876025361087 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G024082F00AtanSeries.hi) = N3.frac (6026711802408531193522113537496363187066471462084756177228735268371601791659547406339568150401850458657097756406646995238481633969148283734076325940876025361087) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G024082F00AtanShifted.lo = N3.frac (6026711802267912018589992433127042973123743060913877687069803052725332348492492879887054248042436655852318778934274818771837273712191414589651817506297092934977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81208736e2ed7353
  have hBridge17 : q11EdgeS001G024082F00AtanShifted.hi = N3.frac (6026711802408531193522113537496363187066471462084756177228735268371601791659547406339568150401850458657097756406646995238481633969148283734076325940876025361087) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3097b6372a42ba9c
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6026711802267912018589992433127042973123743060913877687069803052725332348492492879887054248042436655852318778934274818771837273712191414589651817506297092934977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6026711802267912018589992433127042973123743060913877687069803052725332348492492879887054248042436655852318778934274818771837273712191414589651817506297092934977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G024082F00AtanSeries.lo) = q11EdgeS001G024082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6026711802408531193522113537496363187066471462084756177228735268371601791659547406339568150401850458657097756406646995238481633969148283734076325940876025361087 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6026711802408531193522113537496363187066471462084756177228735268371601791659547406339568150401850458657097756406646995238481633969148283734076325940876025361087 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G024082F00AtanSeries.hi) = q11EdgeS001G024082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G024082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_70a5b7dcec2a62f1 : q11EdgeS001G024082F00AtanPositive.lo = N3.frac (4517324190525310689829087104450788828595464667528726235321210043742352681331715198412278132472071081849438450595256825790491551672551958713568041269714458681886700285540530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5de0988010597799 : q11EdgeS001G024082F00AtanPositive.hi = N3.frac (4517324190527992787754372122053152004950275910679579046826311943812231401111349455590585587231664708729596507331370569144125911816662257008973045929523514448515985959844218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F00AtanPositive_exact : atanP q11EdgeS001G024082F00AtanMagnitude = q11EdgeS001G024082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G024082F00AtanMagnitude q11EdgeS001G024082F00AtanReduced q11EdgeS001G024082F00AtanShifted q11EdgeS001G024082F00AtanPositive
    q11EdgeS001G024082F00AtanReduced_exact q11EdgeS001G024082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F00AtanMagnitude = N3.frac (3634071860067359763429) (141726033275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt7 : (1 : Int) * 141726033275000000000 < (3634071860067359763429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3492345826792359763428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G024082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G024082F00AtanShifted.lo = N3.frac (6026711802267912018589992433127042973123743060913877687069803052725332348492492879887054248042436655852318778934274818771837273712191414589651817506297092934977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81208736e2ed7353
  have hBridge24 : q11EdgeS001G024082F00AtanShifted.hi = N3.frac (6026711802408531193522113537496363187066471462084756177228735268371601791659547406339568150401850458657097756406646995238481633969148283734076325940876025361087) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3097b6372a42ba9c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6026711802408531193522113537496363187066471462084756177228735268371601791659547406339568150401850458657097756406646995238481633969148283734076325940876025361087 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4517324190525310689829087104450788828595464667528726235321210043742352681331715198412278132472071081849438450595256825790491551672551958713568041269714458681886700285540530557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082F00AtanShifted.hi) = N3.frac (4517324190525310689829087104450788828595464667528726235321210043742352681331715198412278132472071081849438450595256825790491551672551958713568041269714458681886700285540530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6026711802267912018589992433127042973123743060913877687069803052725332348492492879887054248042436655852318778934274818771837273712191414589651817506297092934977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4517324190527992787754372122053152004950275910679579046826311943812231401111349455590585587231664708729596507331370569144125911816662257008973045929523514448515985959844218499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082F00AtanShifted.lo) = N3.frac (4517324190527992787754372122053152004950275910679579046826311943812231401111349455590585587231664708729596507331370569144125911816662257008973045929523514448515985959844218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G024082F00AtanPositive.lo = N3.frac (4517324190525310689829087104450788828595464667528726235321210043742352681331715198412278132472071081849438450595256825790491551672551958713568041269714458681886700285540530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70a5b7dcec2a62f1
  have hBridge46 : q11EdgeS001G024082F00AtanPositive.hi = N3.frac (4517324190527992787754372122053152004950275910679579046826311943812231401111349455590585587231664708729596507331370569144125911816662257008973045929523514448515985959844218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5de0988010597799
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4517324190525310689829087104450788828595464667528726235321210043742352681331715198412278132472071081849438450595256825790491551672551958713568041269714458681886700285540530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4517324190525310689829087104450788828595464667528726235321210043742352681331715198412278132472071081849438450595256825790491551672551958713568041269714458681886700285540530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082F00AtanShifted.hi) = q11EdgeS001G024082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4517324190527992787754372122053152004950275910679579046826311943812231401111349455590585587231664708729596507331370569144125911816662257008973045929523514448515985959844218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4517324190527992787754372122053152004950275910679579046826311943812231401111349455590585587231664708729596507331370569144125911816662257008973045929523514448515985959844218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082F00AtanShifted.lo) = q11EdgeS001G024082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G024082F00AtanValue_exact : atanI q11EdgeS001G024082F00AtanArgument = q11EdgeS001G024082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G024082F00AtanArgument q11EdgeS001G024082F00AtanMagnitude q11EdgeS001G024082F00AtanPositive q11EdgeS001G024082F00AtanValue
    q11EdgeS001G024082F00AtanMagnitude_exact q11EdgeS001G024082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F00AtanArgument = N3.frac (3634071860067359763429) (141726033275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt7 : (0 : Int) * 141726033275000000000 ≤ (3634071860067359763429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3634071860067359763429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G024082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082F00AtanPositive.lo = N3.frac (4517324190525310689829087104450788828595464667528726235321210043742352681331715198412278132472071081849438450595256825790491551672551958713568041269714458681886700285540530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70a5b7dcec2a62f1
  have hBridge10 : q11EdgeS001G024082F00AtanPositive.hi = N3.frac (4517324190527992787754372122053152004950275910679579046826311943812231401111349455590585587231664708729596507331370569144125911816662257008973045929523514448515985959844218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5de0988010597799
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1684250430106 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4517324190525310689829087104450788828595464667528726235321210043742352681331715198412278132472071081849438450595256825790491551672551958713568041269714458681886700285540530557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2441327219261168847713538694952299704031111706430940369372110285990939098389168537451568750264474530561096908945701218394259672448864231333502901684932327360112748749737951232 rfl
  have hInt13 : (4517324190525310689829087104450788828595464667528726235321210043742352681331715198412278132472071081849438450595256825790491551672551958713568041269714458681886700285540530557 : Int) * 1099511627776 < ((1684250430106 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 507670379392465362981343902919684372200861112849256699473386907526867838791802769042769275911932524616136904784817649577944153973323919268240768820336511039887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G024082F00AtanPositive.lo) = N3.frac (1684250430106) 1099511627776 := root129_rdn_cert (1684250430106 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1684250430108 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4517324190527992787754372122053152004950275910679579046826311943812231401111349455590585587231664708729596507331370569144125911816662257008973045929523514448515985959844218499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2441327476292296769737804835280579713819444787711433975109452424281762285261639490273498167366240913469246734254398877996987864092350855415279262491788961465878453218101428223 rfl
  have hInt17 : (4517324190527992787754372122053152004950275910679579046826311943812231401111349455590585587231664708729596507331370569144125911816662257008973045929523514448515985959844218499 : Int) * 1099511627776 ≤ (1684250430108 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 507670122361337440957077762591404362412528031568763093736044769236044651919331816220839858810166141707987079476119989975215962329837295186464408013479876934121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G024082F00AtanPositive.hi) = N3.frac (1684250430108) 1099511627776 := root129_rup_cert (1684250430108 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G024082F00AtanValue.lo = N3.frac (842125215053) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G024082F00AtanValue.hi = N3.frac (421062607527) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1684250430106 : Int) * 549755813888 = (842125215053 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G024082F00AtanPositive.lo) = q11EdgeS001G024082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1684250430108 : Int) * 274877906944 = (421062607527 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G024082F00AtanPositive.hi) = q11EdgeS001G024082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G024082F00 : EV := ⟨⟨((399426892151 : Rat) / 1099511627776), ((99856723039 : Rat) / 274877906944)⟩, ⟨((2343107038137 : Rat) / 2199023255552), ((2343107038139 : Rat) / 2199023255552)⟩, ⟨((842125215053 : Rat) / 549755813888), ((421062607527 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G024082F00AtU_exact : edge q11EdgeS001G024082F00U q11EdgeS001G024082Y = q11EdgeS001G024082F00 := by
  refine q11Edge082_exact q11EdgeS001G024082F00U q11EdgeS001G024082Y q11EdgeS001G024082F00LogArgument q11EdgeS001G024082F00AtanArgument q11EdgeS001G024082F00LogValue q11EdgeS001G024082F00AtanValue q11EdgeS001G024082F00
    q11EdgeS001G024082F00LogArgument_exact q11EdgeS001G024082F00AtanArgument_exact q11EdgeS001G024082F00LogValue_exact q11EdgeS001G024082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F00U = N3.frac (3634071860067359763429) (1253064208311491605000) := rfl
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
  have hInt18 : (0 : Int) * 1253064208311491605000 ≤ (3634071860067359763429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3634071860067359763429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G024082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250612841662298321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250612841662298320 rfl
  have hInt22 : (0 : Int) * 250612841662298321 ≤ (28345206655000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28345206655000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G024082F00LogValue.lo = N3.frac (2343107038137) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G024082F00LogValue.hi = N3.frac (2343107038139) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2343107038137 : Int) * (2199023255552 : Int) = (2343107038137 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F00LogValue.lo) = N3.frac (2343107038137) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2343107038139 : Int) * (2199023255552 : Int) = (2343107038139 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F00LogValue.hi) = N3.frac (2343107038139) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G024082F00AtanValue.lo = N3.frac (842125215053) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G024082F00AtanValue.hi = N3.frac (421062607527) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2343107038137 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (144083782585 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F00LogValue.lo) - (1 : Rat)) = N3.frac (144083782585) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (551103466955365153224043528192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3634071860067359763429 : Int) * (144083782585 : Int) * (551103466955365153224043528192000 : Int) = (104722163956842401521776214016793 : Int) * 1253064208311491605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F00LogValue.lo) - (1 : Rat))) = N3.frac (104722163956842401521776214016793) (551103466955365153224043528192000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152747917794395129781420032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28345206655000000 : Int) * (842125215053 : Int) * (2152747917794395129781420032 : Int) = (372972082032243777776796875 : Int) * 250612841662298321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G024082Y * q11EdgeS001G024082F00AtanValue.lo) = N3.frac (372972082032243777776796875) (2152747917794395129781420032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (551103466955365153224043528192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152747917794395129781420032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (551103466955365153224043528192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((104722163956842401521776214016793 : Int) * 2152747917794395129781420032 + (372972082032243777776796875 : Int) * 551103466955365153224043528192000) * (551103466955365153224043528192000 : Int) = (200203016957096808632636214016793 : Int) * 551103466955365153224043528192000 * 2152747917794395129781420032 := rfl
  have hBridge57 : ((q11EdgeS001G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F00AtanValue.lo)) = N3.frac (200203016957096808632636214016793) (551103466955365153224043528192000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2343107038139 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (144083782587 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F00LogValue.hi) - (1 : Rat)) = N3.frac (144083782587) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2755517334776825766120217640960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3634071860067359763429 : Int) * (144083782587 : Int) * (2755517334776825766120217640960000 : Int) = (523610819791480151329015789610823 : Int) * 1253064208311491605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F00LogValue.hi) - (1 : Rat))) = N3.frac (523610819791480151329015789610823) (2755517334776825766120217640960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1076373958897197564890710016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28345206655000000 : Int) * (421062607527 : Int) * (1076373958897197564890710016 : Int) = (186486041016343335815390625 : Int) * 250612841662298321 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G024082Y * q11EdgeS001G024082F00AtanValue.hi) = N3.frac (186486041016343335815390625) (1076373958897197564890710016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2755517334776825766120217640960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1076373958897197564890710016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2755517334776825766120217640960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((523610819791480151329015789610823 : Int) * 1076373958897197564890710016 + (186486041016343335815390625 : Int) * 2755517334776825766120217640960000) * (2755517334776825766120217640960000 : Int) = (1001015084793319091016415789610823 : Int) * 2755517334776825766120217640960000 * 1076373958897197564890710016 := rfl
  have hBridge77 : ((q11EdgeS001G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F00AtanValue.hi)) = N3.frac (1001015084793319091016415789610823) (2755517334776825766120217640960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (551103466955365153224043528192000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (399426892151 : Int) * 551103466955365153224043528192000 ≤ (200203016957096808632636214016793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 540813027240988196374466808250368 rfl
  have hInt80 : (200203016957096808632636214016793 : Int) * 1099511627776 < ((399426892151 : Int)+1) * 551103466955365153224043528192000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10290439714376956849576719941631 rfl
  have hBridge81 : (rdn ((q11EdgeS001G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F00AtanValue.lo))) = N3.frac (399426892151) 1099511627776 := root129_rdn_cert (399426892151 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2755517334776825766120217640960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((399426892156 : Int)-1) * 2755517334776825766120217640960000 < (1001015084793319091016415789610823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296722015910598731365915608219647 rfl
  have hInt84 : (1001015084793319091016415789610823 : Int) * 1099511627776 ≤ (399426892156 : Int) * 2755517334776825766120217640960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2458795318866227034754302032740352 rfl
  have hBridge85 : (rup ((q11EdgeS001G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F00AtanValue.hi))) = N3.frac (399426892156) 1099511627776 := root129_rup_cert (399426892156 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G024082F00.g.lo = N3.frac (399426892151) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (399426892151 : Int) * 1099511627776 = (399426892151 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F00AtanValue.lo))) = q11EdgeS001G024082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G024082F00.g.hi = N3.frac (99856723039) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (399426892156 : Int) * 274877906944 = (99856723039 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F00AtanValue.hi))) = q11EdgeS001G024082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G024082F00.l.lo = N3.frac (2343107038137) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2343107038137 : Int) * 2199023255552 = (2343107038137 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F00LogValue.lo) = q11EdgeS001G024082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G024082F00.l.hi = N3.frac (2343107038139) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2343107038139 : Int) * 2199023255552 = (2343107038139 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F00LogValue.hi) = q11EdgeS001G024082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G024082F00.a.lo = N3.frac (842125215053) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (842125215053 : Int) * 549755813888 = (842125215053 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G024082F00AtanValue.lo = q11EdgeS001G024082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G024082F00.a.hi = N3.frac (421062607527) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (421062607527 : Int) * 274877906944 = (421062607527 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G024082F00AtanValue.hi = q11EdgeS001G024082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G024082F00_exact : edge (q11EdgeS001G024082X + frequencyEdge 0) q11EdgeS001G024082Y = q11EdgeS001G024082F00 := by
  rw [q11EdgeS001G024082F00U_exact]
  exact q11EdgeS001G024082F00AtU_exact

end Li2Lean.P0.Q11Data
end
