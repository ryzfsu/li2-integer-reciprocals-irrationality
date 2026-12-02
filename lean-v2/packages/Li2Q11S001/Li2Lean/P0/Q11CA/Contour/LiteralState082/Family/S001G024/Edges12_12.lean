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
def q11EdgeS001G024082F03U : Rat := ((7393264485001834578429 : Rat) / 1253064208311491605000)
def q11EdgeS001G024082F03LogArgument : Rat := ((54680446013697308679313773953808012152108041 : Rat) / 1570169910151305226732974699985476025000000)
def q11EdgeS001G024082F03AtanArgument : Rat := ((7393264485001834578429 : Rat) / 141726033275000000000)
theorem q11EdgeS001G024082F03U_exact : q11EdgeS001G024082X + frequencyEdge 3 = q11EdgeS001G024082F03U := by
  have hBridge1 : q11EdgeS001G024082X = N3.frac (3007539755911613960929) (1253064208311491605000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007539755911613960929 : Int) * 2 + (7 : Int) * 1253064208311491605000) * (1253064208311491605000 : Int) = (7393264485001834578429 : Int) * 1253064208311491605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G024082X + frequencyEdge 3) = N3.frac (7393264485001834578429) (1253064208311491605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G024082F03U = N3.frac (7393264485001834578429) (1253064208311491605000) := rfl
  have hInt9 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7393264485001834578429 : Int) * 1253064208311491605000 = (7393264485001834578429 : Int) * 1253064208311491605000 := rfl
  have hBridge12 : (q11EdgeS001G024082X + frequencyEdge 3) = q11EdgeS001G024082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G024082F03LogArgument_exact : q11EdgeS001G024082F03U ^ 2 + q11EdgeS001G024082Y ^ 2 = q11EdgeS001G024082F03LogArgument := by
  have hBridge1 : q11EdgeS001G024082F03U = N3.frac (7393264485001834578429) (1253064208311491605000) := rfl
  have hInt2 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7393264485001834578429 : Int) * (7393264485001834578429 : Int) * (1570169910151305226732974699985476025000000 : Int) = (54660359745189442272088148953808012152108041 : Int) * 1253064208311491605000 * 1253064208311491605000 := rfl
  have hBridge6 : (q11EdgeS001G024082F03U * q11EdgeS001G024082F03U) = N3.frac (54660359745189442272088148953808012152108041) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F03U ^ 2) = (q11EdgeS001G024082F03U * q11EdgeS001G024082F03U) := pow_two q11EdgeS001G024082F03U
  have hBridge8 : (q11EdgeS001G024082F03U ^ 2) = N3.frac (54660359745189442272088148953808012152108041) (1570169910151305226732974699985476025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((54660359745189442272088148953808012152108041 : Int) * 62806796406052209069318987999419041 + (803450740314656289025000000000000 : Int) * 1570169910151305226732974699985476025000000) * (1570169910151305226732974699985476025000000 : Int) = (54680446013697308679313773953808012152108041 : Int) * 1570169910151305226732974699985476025000000 * 62806796406052209069318987999419041 := rfl
  have hBridge21 : ((q11EdgeS001G024082F03U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = N3.frac (54680446013697308679313773953808012152108041) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G024082F03LogArgument = N3.frac (54680446013697308679313773953808012152108041) (1570169910151305226732974699985476025000000) := rfl
  have hInt23 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54680446013697308679313773953808012152108041 : Int) * 1570169910151305226732974699985476025000000 = (54680446013697308679313773953808012152108041 : Int) * 1570169910151305226732974699985476025000000 := rfl
  have hBridge26 : ((q11EdgeS001G024082F03U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = q11EdgeS001G024082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G024082F03AtanArgument_exact : q11EdgeS001G024082F03U / q11EdgeS001G024082Y = q11EdgeS001G024082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G024082F03U = N3.frac (7393264485001834578429) (1253064208311491605000) := rfl
  have hBridge2 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28345206655000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7393264485001834578429 : Int) * 250612841662298321 * (141726033275000000000 : Int) = (7393264485001834578429 : Int) * 1253064208311491605000 * (28345206655000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G024082F03U / q11EdgeS001G024082Y) = N3.frac (7393264485001834578429) (141726033275000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G024082F03AtanArgument = N3.frac (7393264485001834578429) (141726033275000000000) := rfl
  have hInt10 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7393264485001834578429 : Int) * 141726033275000000000 = (7393264485001834578429 : Int) * 141726033275000000000 := rfl
  have hBridge13 : (q11EdgeS001G024082F03U / q11EdgeS001G024082Y) = q11EdgeS001G024082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G024082F03LogK : Int := 5
def q11EdgeS001G024082F03LogDown : Rat := ((1196562108807 : Rat) / 1099511627776)
def q11EdgeS001G024082F03LogUp : Rat := ((149570263601 : Rat) / 137438953472)
def q11EdgeS001G024082F03LogY : Rat := ((97050481031 : Rat) / 2296073736583)
theorem q11EdgeS001G024082F03LogK_exact : logRed q11EdgeS001G024082F03LogArgument = q11EdgeS001G024082F03LogK := by
  have hBridge1 : q11EdgeS001G024082F03LogArgument = N3.frac (54680446013697308679313773953808012152108041) (1570169910151305226732974699985476025000000) := rfl
  have hInt2 : (1570169910151305226732974699985476025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-283706687787984430973742515403028863770439 : Int) * 54680446013697308679313773953808012152108041 + (9879955108693218656753993020825406401381654 : Int) * 1570169910151305226732974699985476025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G024082F03LogArgument.num = (54680446013697308679313773953808012152108041 : Int) ∧ q11EdgeS001G024082F03LogArgument.den = (1570169910151305226732974699985476025000000 : Nat) := N3.canonical hInt2 (-283706687787984430973742515403028863770439) (9879955108693218656753993020825406401381654) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 54680446013697308679313773953808012152108041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (54680446013697308679313773953808012152108041 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 54680446013697308679313773953808012152108041 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1570169910151305226732974699985476025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1570169910151305226732974699985476025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1570169910151305226732974699985476025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50245437124841767255455190399535232800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54680446013697308679313773953808012152108041 : Int) * 1 * (50245437124841767255455190399535232800000000 : Int) = (54680446013697308679313773953808012152108041 : Int) * 1570169910151305226732974699985476025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G024082F03LogArgument / pow2z (5 : Int)) = N3.frac (54680446013697308679313773953808012152108041) (50245437124841767255455190399535232800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50245437124841767255455190399535232800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50245437124841767255455190399535232799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (54680446013697308679313773953808012152108041 : Int) * 3 ≤ (4 : Int) * 50245437124841767255455190399535232800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36940410458275142983879439736716894743675877 rfl
  have hBridge42 : (q11EdgeS001G024082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50245437124841767255455190399535232800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50245437124841767255455190399535232799999999 rfl
  have hInt45 : (2 : Int) * 50245437124841767255455190399535232800000000 ≤ (54680446013697308679313773953808012152108041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63550463791408391527030941062353570856324123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G024082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G024082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G024082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54680446013697308679313773953808012152108041 : Int) - (Nat.log2 1570169910151305226732974699985476025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G024082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G024082F03LogDown_exact : rdn (q11EdgeS001G024082F03LogArgument / pow2z q11EdgeS001G024082F03LogK) = q11EdgeS001G024082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G024082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G024082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F03LogArgument = N3.frac (54680446013697308679313773953808012152108041) (1570169910151305226732974699985476025000000) := rfl
  have hInt10 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50245437124841767255455190399535232800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54680446013697308679313773953808012152108041 : Int) * 1 * (50245437124841767255455190399535232800000000 : Int) = (54680446013697308679313773953808012152108041 : Int) * 1570169910151305226732974699985476025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F03LogArgument / pow2z q11EdgeS001G024082F03LogK) = N3.frac (54680446013697308679313773953808012152108041) (50245437124841767255455190399535232800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50245437124841767255455190399535232800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1196562108807 : Int) * 50245437124841767255455190399535232800000000 ≤ (54680446013697308679313773953808012152108041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7826304762477079447579843291425800128546816 rfl
  have hInt18 : (54680446013697308679313773953808012152108041 : Int) * 1099511627776 < ((1196562108807 : Int)+1) * 50245437124841767255455190399535232800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42419132362364687807875347108109432671453183 rfl
  have hBridge19 : (rdn (q11EdgeS001G024082F03LogArgument / pow2z q11EdgeS001G024082F03LogK)) = N3.frac (1196562108807) 1099511627776 := root129_rdn_cert (1196562108807 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082F03LogDown = N3.frac (1196562108807) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196562108807 : Int) * 1099511627776 = (1196562108807 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G024082F03LogArgument / pow2z q11EdgeS001G024082F03LogK)) = q11EdgeS001G024082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082F03LogUp_exact : rup (q11EdgeS001G024082F03LogArgument / pow2z q11EdgeS001G024082F03LogK) = q11EdgeS001G024082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G024082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G024082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F03LogArgument = N3.frac (54680446013697308679313773953808012152108041) (1570169910151305226732974699985476025000000) := rfl
  have hInt10 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50245437124841767255455190399535232800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54680446013697308679313773953808012152108041 : Int) * 1 * (50245437124841767255455190399535232800000000 : Int) = (54680446013697308679313773953808012152108041 : Int) * 1570169910151305226732974699985476025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F03LogArgument / pow2z q11EdgeS001G024082F03LogK) = N3.frac (54680446013697308679313773953808012152108041) (50245437124841767255455190399535232800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50245437124841767255455190399535232800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1196562108808 : Int)-1) * 50245437124841767255455190399535232800000000 < (54680446013697308679313773953808012152108041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7826304762477079447579843291425800128546815 rfl
  have hInt18 : (54680446013697308679313773953808012152108041 : Int) * 1099511627776 ≤ (1196562108808 : Int) * 50245437124841767255455190399535232800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42419132362364687807875347108109432671453184 rfl
  have hBridge19 : (rup (q11EdgeS001G024082F03LogArgument / pow2z q11EdgeS001G024082F03LogK)) = N3.frac (1196562108808) 1099511627776 := root129_rup_cert (1196562108808 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082F03LogUp = N3.frac (149570263601) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196562108808 : Int) * 137438953472 = (149570263601 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G024082F03LogArgument / pow2z q11EdgeS001G024082F03LogK)) = q11EdgeS001G024082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082F03LogY_exact : logCoordinate q11EdgeS001G024082F03LogDown = q11EdgeS001G024082F03LogY := by
  have hBridge1 : q11EdgeS001G024082F03LogDown = N3.frac (1196562108807) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1196562108807 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (97050481031 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G024082F03LogDown - (1 : Rat)) = N3.frac (97050481031) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1196562108807 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2296073736583 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G024082F03LogDown + (1 : Rat)) = N3.frac (2296073736583) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97050481031 : Int) * 1099511627776 * (2296073736583 : Int) = (97050481031 : Int) * 1099511627776 * (2296073736583 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G024082F03LogDown - (1 : Rat)) / (q11EdgeS001G024082F03LogDown + (1 : Rat))) = N3.frac (97050481031) (2296073736583) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G024082F03LogDown = ((q11EdgeS001G024082F03LogDown - (1 : Rat)) / (q11EdgeS001G024082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G024082F03LogDown = N3.frac (97050481031) (2296073736583) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G024082F03LogY = N3.frac (97050481031) (2296073736583) := rfl
  have hInt23 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97050481031 : Int) * 2296073736583 = (97050481031 : Int) * 2296073736583 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G024082F03LogDown = q11EdgeS001G024082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G024082F03LogH0 : Rat := ((2017076379904660856043276266898489005761753259622241758005765689089129148988113218200222974261768547101046210703396147588068596 : Rat) / 2015874580833559255304215897959898316891657822750034744233292456159664606154990271369594936855991907300400277591353744023232255)
def q11EdgeS001G024082F03LogH1 : Rat := ((127595829435076866393994941360666988447380065492584132709369830799068348823893863108225419389834136581 : Rat) / 382377074979079024826993126589215832831383123639522466830688175617985862286607156260281267393264405295)
def q11EdgeS001G024082F03LogH2 : Rat := ((14524621189662997780307139854486399280473664648071819409631373375447810609056 : Rat) / 72530418737210238836059830098488457210286450779928016906615695776199972482655)
def q11EdgeS001G024082F03LogH3 : Rat := ((2755386088846255433844385561860159189348964418049935 : Rat) / 19260899203949499664884549725849093027447049520002453)
def q11EdgeS001G024082F03LogH4 : Rat := ((58076269804903552815081428 : Rat) / 521923505778795747579073011)
def q11EdgeS001G024082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082F03LogP1 : Rat := ((9418795868348490822961 : Rat) / 5271954603826219672515889)
def q11EdgeS001G024082F03LogP2 : Rat := ((88713715609618601270803418503984035044807521 : Rat) / 27793505344804472820901226155626396865002957460321)
def q11EdgeS001G024082F03LogP3 : Rat := ((835576378049718698466106885409795574554105765480093665503132289681 : Rat) / 146526098459010583507191575956542337798558486424097003851748880355959540369)
def q11EdgeS001G024082F03LogP4 : Rat := ((7870123337264287075308223595747135441197145509846019401727469257859331465862183938165441 : Rat) / 772478939351674797630289144624678450164410350786914074405430657814112853104256881333901550289423041)
def q11EdgeS001G024082F03LogP5 : Rat := ((74127085172417903287486704391272340289996948911093563919008824737720476362616347473960218149217818470659490801 : Rat) / 4072473900673857081422658379716966296750823884343504533804631224564979002333313679534535225971700822829091469881522715198449)
def q11EdgeS001G024082F03LogP6 : Rat := ((698187883554686423968839443120319722972773414549952633323960274007783648187472147043777859086543725984017697048728042649645699081761 : Rat) / 21469897529619663694714588898378023861087227076497404761459236721183529256830433484869279997540020968548892635261226375131508009928267819709740656161)
theorem q11EdgeS001G024082F03LogH6_exact : hsum (q11EdgeS001G024082F03LogY ^ 2) 6 0 = q11EdgeS001G024082F03LogH6 := by
  have hBridge1 : q11EdgeS001G024082F03LogY = N3.frac (97050481031) (2296073736583) := rfl
  have hInt2 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97050481031 : Int) * (97050481031 : Int) * (5271954603826219672515889 : Int) = (9418795868348490822961 : Int) * 2296073736583 * 2296073736583 := rfl
  have hBridge6 : (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) = N3.frac (9418795868348490822961) (5271954603826219672515889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F03LogY ^ 2) = (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) := pow_two q11EdgeS001G024082F03LogY
  have hBridge8 : (q11EdgeS001G024082F03LogY ^ 2) = N3.frac (9418795868348490822961) (5271954603826219672515889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G024082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G024082F03LogH5_exact : hsum (q11EdgeS001G024082F03LogY ^ 2) 5 1 = q11EdgeS001G024082F03LogH5 := by
  have hBridge1 : q11EdgeS001G024082F03LogY = N3.frac (97050481031) (2296073736583) := rfl
  have hInt2 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97050481031 : Int) * (97050481031 : Int) * (5271954603826219672515889 : Int) = (9418795868348490822961 : Int) * 2296073736583 * 2296073736583 := rfl
  have hBridge6 : (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) = N3.frac (9418795868348490822961) (5271954603826219672515889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F03LogY ^ 2) = (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) := pow_two q11EdgeS001G024082F03LogY
  have hBridge8 : (q11EdgeS001G024082F03LogY ^ 2) = N3.frac (9418795868348490822961) (5271954603826219672515889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9418795868348490822961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5271954603826219672515889 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G024082F03LogY ^ 2) * q11EdgeS001G024082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082F03LogY ^ 2) * q11EdgeS001G024082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082F03LogY ^ 2) * q11EdgeS001G024082F03LogH6)) = q11EdgeS001G024082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F03LogY ^ 2) 5 0 q11EdgeS001G024082F03LogH6 q11EdgeS001G024082F03LogH5 q11EdgeS001G024082F03LogH6_exact hBridge32
theorem q11EdgeS001G024082F03LogH4_exact : hsum (q11EdgeS001G024082F03LogY ^ 2) 4 2 = q11EdgeS001G024082F03LogH4 := by
  have hBridge1 : q11EdgeS001G024082F03LogY = N3.frac (97050481031) (2296073736583) := rfl
  have hInt2 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97050481031 : Int) * (97050481031 : Int) * (5271954603826219672515889 : Int) = (9418795868348490822961 : Int) * 2296073736583 * 2296073736583 := rfl
  have hBridge6 : (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) = N3.frac (9418795868348490822961) (5271954603826219672515889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F03LogY ^ 2) = (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) := pow_two q11EdgeS001G024082F03LogY
  have hBridge8 : (q11EdgeS001G024082F03LogY ^ 2) = N3.frac (9418795868348490822961) (5271954603826219672515889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F03LogH4 = N3.frac (58076269804903552815081428) (521923505778795747579073011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57991500642088416397674779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9418795868348490822961 : Int) * (1 : Int) * (57991500642088416397674779 : Int) = (9418795868348490822961 : Int) * 5271954603826219672515889 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G024082F03LogY ^ 2) * q11EdgeS001G024082F03LogH5) = N3.frac (9418795868348490822961) (57991500642088416397674779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57991500642088416397674779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (521923505778795747579073011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57991500642088416397674779 + (9418795868348490822961 : Int) * 9) * (521923505778795747579073011 : Int) = (58076269804903552815081428 : Int) * 9 * 57991500642088416397674779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082F03LogY ^ 2) * q11EdgeS001G024082F03LogH5)) = N3.frac (58076269804903552815081428) (521923505778795747579073011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (521923505778795747579073011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (521923505778795747579073011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58076269804903552815081428 : Int) * 521923505778795747579073011 = (58076269804903552815081428 : Int) * 521923505778795747579073011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082F03LogY ^ 2) * q11EdgeS001G024082F03LogH5)) = q11EdgeS001G024082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F03LogY ^ 2) 4 1 q11EdgeS001G024082F03LogH5 q11EdgeS001G024082F03LogH4 q11EdgeS001G024082F03LogH5_exact hBridge32
theorem q11EdgeS001G024082F03LogH3_exact : hsum (q11EdgeS001G024082F03LogY ^ 2) 3 3 = q11EdgeS001G024082F03LogH3 := by
  have hBridge1 : q11EdgeS001G024082F03LogY = N3.frac (97050481031) (2296073736583) := rfl
  have hInt2 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97050481031 : Int) * (97050481031 : Int) * (5271954603826219672515889 : Int) = (9418795868348490822961 : Int) * 2296073736583 * 2296073736583 := rfl
  have hBridge6 : (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) = N3.frac (9418795868348490822961) (5271954603826219672515889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F03LogY ^ 2) = (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) := pow_two q11EdgeS001G024082F03LogY
  have hBridge8 : (q11EdgeS001G024082F03LogY ^ 2) = N3.frac (9418795868348490822961) (5271954603826219672515889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F03LogH3 = N3.frac (2755386088846255433844385561860159189348964418049935) (19260899203949499664884549725849093027447049520002453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F03LogH4 = N3.frac (58076269804903552815081428) (521923505778795747579073011) := rfl
  have hInt19 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (521923505778795747579073011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2751557029135642809269221389407013289635292788571779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9418795868348490822961 : Int) * (58076269804903552815081428 : Int) * (2751557029135642809269221389407013289635292788571779 : Int) = (547008530087517796452024636163699959095947068308 : Int) * 5271954603826219672515889 * 521923505778795747579073011 := rfl
  have hBridge23 : ((q11EdgeS001G024082F03LogY ^ 2) * q11EdgeS001G024082F03LogH4) = N3.frac (547008530087517796452024636163699959095947068308) (2751557029135642809269221389407013289635292788571779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2751557029135642809269221389407013289635292788571779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19260899203949499664884549725849093027447049520002453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2751557029135642809269221389407013289635292788571779 + (547008530087517796452024636163699959095947068308 : Int) * 7) * (19260899203949499664884549725849093027447049520002453 : Int) = (2755386088846255433844385561860159189348964418049935 : Int) * 7 * 2751557029135642809269221389407013289635292788571779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082F03LogY ^ 2) * q11EdgeS001G024082F03LogH4)) = N3.frac (2755386088846255433844385561860159189348964418049935) (19260899203949499664884549725849093027447049520002453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19260899203949499664884549725849093027447049520002453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19260899203949499664884549725849093027447049520002453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2755386088846255433844385561860159189348964418049935 : Int) * 19260899203949499664884549725849093027447049520002453 = (2755386088846255433844385561860159189348964418049935 : Int) * 19260899203949499664884549725849093027447049520002453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082F03LogY ^ 2) * q11EdgeS001G024082F03LogH4)) = q11EdgeS001G024082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F03LogY ^ 2) 3 2 q11EdgeS001G024082F03LogH4 q11EdgeS001G024082F03LogH3 q11EdgeS001G024082F03LogH4_exact hBridge32
theorem q11EdgeS001G024082F03LogH2_exact : hsum (q11EdgeS001G024082F03LogY ^ 2) 2 4 = q11EdgeS001G024082F03LogH2 := by
  have hBridge1 : q11EdgeS001G024082F03LogY = N3.frac (97050481031) (2296073736583) := rfl
  have hInt2 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97050481031 : Int) * (97050481031 : Int) * (5271954603826219672515889 : Int) = (9418795868348490822961 : Int) * 2296073736583 * 2296073736583 := rfl
  have hBridge6 : (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) = N3.frac (9418795868348490822961) (5271954603826219672515889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F03LogY ^ 2) = (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) := pow_two q11EdgeS001G024082F03LogY
  have hBridge8 : (q11EdgeS001G024082F03LogY ^ 2) = N3.frac (9418795868348490822961) (5271954603826219672515889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F03LogH2 = N3.frac (14524621189662997780307139854486399280473664648071819409631373375447810609056) (72530418737210238836059830098488457210286450779928016906615695776199972482655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F03LogH3 = N3.frac (2755386088846255433844385561860159189348964418049935) (19260899203949499664884549725849093027447049520002453) := rfl
  have hInt19 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19260899203949499664884549725849093027447049520002453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14506083747442047767211966019697691442057290155985603381323139155239994496531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9418795868348490822961 : Int) * (2755386088846255433844385561860159189348964418049935 : Int) * (14506083747442047767211966019697691442057290155985603381323139155239994496531 : Int) = (3707488444190002619034766957741567683274898417243205661646844041563222505 : Int) * 5271954603826219672515889 * 19260899203949499664884549725849093027447049520002453 := rfl
  have hBridge23 : ((q11EdgeS001G024082F03LogY ^ 2) * q11EdgeS001G024082F03LogH3) = N3.frac (3707488444190002619034766957741567683274898417243205661646844041563222505) (14506083747442047767211966019697691442057290155985603381323139155239994496531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14506083747442047767211966019697691442057290155985603381323139155239994496531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72530418737210238836059830098488457210286450779928016906615695776199972482655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14506083747442047767211966019697691442057290155985603381323139155239994496531 + (3707488444190002619034766957741567683274898417243205661646844041563222505 : Int) * 5) * (72530418737210238836059830098488457210286450779928016906615695776199972482655 : Int) = (14524621189662997780307139854486399280473664648071819409631373375447810609056 : Int) * 5 * 14506083747442047767211966019697691442057290155985603381323139155239994496531 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082F03LogY ^ 2) * q11EdgeS001G024082F03LogH3)) = N3.frac (14524621189662997780307139854486399280473664648071819409631373375447810609056) (72530418737210238836059830098488457210286450779928016906615695776199972482655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72530418737210238836059830098488457210286450779928016906615695776199972482655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72530418737210238836059830098488457210286450779928016906615695776199972482655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14524621189662997780307139854486399280473664648071819409631373375447810609056 : Int) * 72530418737210238836059830098488457210286450779928016906615695776199972482655 = (14524621189662997780307139854486399280473664648071819409631373375447810609056 : Int) * 72530418737210238836059830098488457210286450779928016906615695776199972482655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082F03LogY ^ 2) * q11EdgeS001G024082F03LogH3)) = q11EdgeS001G024082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F03LogY ^ 2) 2 3 q11EdgeS001G024082F03LogH3 q11EdgeS001G024082F03LogH2 q11EdgeS001G024082F03LogH3_exact hBridge32
theorem q11EdgeS001G024082F03LogH1_exact : hsum (q11EdgeS001G024082F03LogY ^ 2) 1 5 = q11EdgeS001G024082F03LogH1 := by
  have hBridge1 : q11EdgeS001G024082F03LogY = N3.frac (97050481031) (2296073736583) := rfl
  have hInt2 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97050481031 : Int) * (97050481031 : Int) * (5271954603826219672515889 : Int) = (9418795868348490822961 : Int) * 2296073736583 * 2296073736583 := rfl
  have hBridge6 : (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) = N3.frac (9418795868348490822961) (5271954603826219672515889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F03LogY ^ 2) = (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) := pow_two q11EdgeS001G024082F03LogY
  have hBridge8 : (q11EdgeS001G024082F03LogY ^ 2) = N3.frac (9418795868348490822961) (5271954603826219672515889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F03LogH1 = N3.frac (127595829435076866393994941360666988447380065492584132709369830799068348823893863108225419389834136581) (382377074979079024826993126589215832831383123639522466830688175617985862286607156260281267393264405295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F03LogH2 = N3.frac (14524621189662997780307139854486399280473664648071819409631373375447810609056) (72530418737210238836059830098488457210286450779928016906615695776199972482655) := rfl
  have hInt19 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72530418737210238836059830098488457210286450779928016906615695776199972482655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (382377074979079024826993126589215832831383123639522466830688175617985862286607156260281267393264405295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9418795868348490822961 : Int) * (14524621189662997780307139854486399280473664648071819409631373375447810609056 : Int) * (382377074979079024826993126589215832831383123639522466830688175617985862286607156260281267393264405295 : Int) = (136804442050524784997232497595044170252357612743310432473772259739728061691477688131663592079334816 : Int) * 5271954603826219672515889 * 72530418737210238836059830098488457210286450779928016906615695776199972482655 := rfl
  have hBridge23 : ((q11EdgeS001G024082F03LogY ^ 2) * q11EdgeS001G024082F03LogH2) = N3.frac (136804442050524784997232497595044170252357612743310432473772259739728061691477688131663592079334816) (382377074979079024826993126589215832831383123639522466830688175617985862286607156260281267393264405295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (382377074979079024826993126589215832831383123639522466830688175617985862286607156260281267393264405295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (382377074979079024826993126589215832831383123639522466830688175617985862286607156260281267393264405295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 382377074979079024826993126589215832831383123639522466830688175617985862286607156260281267393264405295 + (136804442050524784997232497595044170252357612743310432473772259739728061691477688131663592079334816 : Int) * 3) * (382377074979079024826993126589215832831383123639522466830688175617985862286607156260281267393264405295 : Int) = (127595829435076866393994941360666988447380065492584132709369830799068348823893863108225419389834136581 : Int) * 3 * 382377074979079024826993126589215832831383123639522466830688175617985862286607156260281267393264405295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082F03LogY ^ 2) * q11EdgeS001G024082F03LogH2)) = N3.frac (127595829435076866393994941360666988447380065492584132709369830799068348823893863108225419389834136581) (382377074979079024826993126589215832831383123639522466830688175617985862286607156260281267393264405295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (382377074979079024826993126589215832831383123639522466830688175617985862286607156260281267393264405295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (382377074979079024826993126589215832831383123639522466830688175617985862286607156260281267393264405295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (127595829435076866393994941360666988447380065492584132709369830799068348823893863108225419389834136581 : Int) * 382377074979079024826993126589215832831383123639522466830688175617985862286607156260281267393264405295 = (127595829435076866393994941360666988447380065492584132709369830799068348823893863108225419389834136581 : Int) * 382377074979079024826993126589215832831383123639522466830688175617985862286607156260281267393264405295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082F03LogY ^ 2) * q11EdgeS001G024082F03LogH2)) = q11EdgeS001G024082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F03LogY ^ 2) 1 4 q11EdgeS001G024082F03LogH2 q11EdgeS001G024082F03LogH1 q11EdgeS001G024082F03LogH2_exact hBridge32
theorem q11EdgeS001G024082F03LogH0_exact : hsum (q11EdgeS001G024082F03LogY ^ 2) 0 6 = q11EdgeS001G024082F03LogH0 := by
  have hBridge1 : q11EdgeS001G024082F03LogY = N3.frac (97050481031) (2296073736583) := rfl
  have hInt2 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97050481031 : Int) * (97050481031 : Int) * (5271954603826219672515889 : Int) = (9418795868348490822961 : Int) * 2296073736583 * 2296073736583 := rfl
  have hBridge6 : (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) = N3.frac (9418795868348490822961) (5271954603826219672515889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F03LogY ^ 2) = (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) := pow_two q11EdgeS001G024082F03LogY
  have hBridge8 : (q11EdgeS001G024082F03LogY ^ 2) = N3.frac (9418795868348490822961) (5271954603826219672515889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F03LogH0 = N3.frac (2017076379904660856043276266898489005761753259622241758005765689089129148988113218200222974261768547101046210703396147588068596) (2015874580833559255304215897959898316891657822750034744233292456159664606154990271369594936855991907300400277591353744023232255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F03LogH1 = N3.frac (127595829435076866393994941360666988447380065492584132709369830799068348823893863108225419389834136581) (382377074979079024826993126589215832831383123639522466830688175617985862286607156260281267393264405295) := rfl
  have hInt19 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (382377074979079024826993126589215832831383123639522466830688175617985862286607156260281267393264405295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2015874580833559255304215897959898316891657822750034744233292456159664606154990271369594936855991907300400277591353744023232255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9418795868348490822961 : Int) * (127595829435076866393994941360666988447380065492584132709369830799068348823893863108225419389834136581 : Int) * (2015874580833559255304215897959898316891657822750034744233292456159664606154990271369594936855991907300400277591353744023232255 : Int) = (1201799071101600739060368938590688870095436872207013772473232929464542833122946830628037405776639800645933112042403564836341 : Int) * 5271954603826219672515889 * 382377074979079024826993126589215832831383123639522466830688175617985862286607156260281267393264405295 := rfl
  have hBridge23 : ((q11EdgeS001G024082F03LogY ^ 2) * q11EdgeS001G024082F03LogH1) = N3.frac (1201799071101600739060368938590688870095436872207013772473232929464542833122946830628037405776639800645933112042403564836341) (2015874580833559255304215897959898316891657822750034744233292456159664606154990271369594936855991907300400277591353744023232255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2015874580833559255304215897959898316891657822750034744233292456159664606154990271369594936855991907300400277591353744023232255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2015874580833559255304215897959898316891657822750034744233292456159664606154990271369594936855991907300400277591353744023232255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2015874580833559255304215897959898316891657822750034744233292456159664606154990271369594936855991907300400277591353744023232255 + (1201799071101600739060368938590688870095436872207013772473232929464542833122946830628037405776639800645933112042403564836341 : Int) * 1) * (2015874580833559255304215897959898316891657822750034744233292456159664606154990271369594936855991907300400277591353744023232255 : Int) = (2017076379904660856043276266898489005761753259622241758005765689089129148988113218200222974261768547101046210703396147588068596 : Int) * 1 * 2015874580833559255304215897959898316891657822750034744233292456159664606154990271369594936855991907300400277591353744023232255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082F03LogY ^ 2) * q11EdgeS001G024082F03LogH1)) = N3.frac (2017076379904660856043276266898489005761753259622241758005765689089129148988113218200222974261768547101046210703396147588068596) (2015874580833559255304215897959898316891657822750034744233292456159664606154990271369594936855991907300400277591353744023232255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2015874580833559255304215897959898316891657822750034744233292456159664606154990271369594936855991907300400277591353744023232255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2015874580833559255304215897959898316891657822750034744233292456159664606154990271369594936855991907300400277591353744023232255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2017076379904660856043276266898489005761753259622241758005765689089129148988113218200222974261768547101046210703396147588068596 : Int) * 2015874580833559255304215897959898316891657822750034744233292456159664606154990271369594936855991907300400277591353744023232255 = (2017076379904660856043276266898489005761753259622241758005765689089129148988113218200222974261768547101046210703396147588068596 : Int) * 2015874580833559255304215897959898316891657822750034744233292456159664606154990271369594936855991907300400277591353744023232255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082F03LogY ^ 2) * q11EdgeS001G024082F03LogH1)) = q11EdgeS001G024082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F03LogY ^ 2) 0 5 q11EdgeS001G024082F03LogH1 q11EdgeS001G024082F03LogH0 q11EdgeS001G024082F03LogH1_exact hBridge32
theorem q11EdgeS001G024082F03LogP0_exact : (q11EdgeS001G024082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G024082F03LogP0 := by
  have hBridge1 : q11EdgeS001G024082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G024082F03LogP1_exact : (q11EdgeS001G024082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G024082F03LogP1 := by
  have hBridge1 : q11EdgeS001G024082F03LogP1 = N3.frac (9418795868348490822961) (5271954603826219672515889) := rfl
  have hBridge2 : q11EdgeS001G024082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082F03LogY = N3.frac (97050481031) (2296073736583) := rfl
  have hInt4 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97050481031 : Int) * (97050481031 : Int) * (5271954603826219672515889 : Int) = (9418795868348490822961 : Int) * 2296073736583 * 2296073736583 := rfl
  have hBridge8 : (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) = N3.frac (9418795868348490822961) (5271954603826219672515889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F03LogY ^ 2) = (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) := pow_two q11EdgeS001G024082F03LogY
  have hBridge10 : (q11EdgeS001G024082F03LogY ^ 2) = N3.frac (9418795868348490822961) (5271954603826219672515889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9418795868348490822961 : Int) * (5271954603826219672515889 : Int) = (9418795868348490822961 : Int) * 1 * 5271954603826219672515889 := rfl
  have hBridge15 : (q11EdgeS001G024082F03LogP0 * (q11EdgeS001G024082F03LogY ^ 2)) = N3.frac (9418795868348490822961) (5271954603826219672515889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9418795868348490822961 : Int) * 5271954603826219672515889 = (9418795868348490822961 : Int) * 5271954603826219672515889 := rfl
  have hBridge19 : (q11EdgeS001G024082F03LogP0 * (q11EdgeS001G024082F03LogY ^ 2)) = q11EdgeS001G024082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F03LogY ^ 2) 0 q11EdgeS001G024082F03LogP0 q11EdgeS001G024082F03LogP1 q11EdgeS001G024082F03LogP0_exact hBridge19
theorem q11EdgeS001G024082F03LogP2_exact : (q11EdgeS001G024082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G024082F03LogP2 := by
  have hBridge1 : q11EdgeS001G024082F03LogP2 = N3.frac (88713715609618601270803418503984035044807521) (27793505344804472820901226155626396865002957460321) := rfl
  have hBridge2 : q11EdgeS001G024082F03LogP1 = N3.frac (9418795868348490822961) (5271954603826219672515889) := rfl
  have hBridge3 : q11EdgeS001G024082F03LogY = N3.frac (97050481031) (2296073736583) := rfl
  have hInt4 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97050481031 : Int) * (97050481031 : Int) * (5271954603826219672515889 : Int) = (9418795868348490822961 : Int) * 2296073736583 * 2296073736583 := rfl
  have hBridge8 : (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) = N3.frac (9418795868348490822961) (5271954603826219672515889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F03LogY ^ 2) = (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) := pow_two q11EdgeS001G024082F03LogY
  have hBridge10 : (q11EdgeS001G024082F03LogY ^ 2) = N3.frac (9418795868348490822961) (5271954603826219672515889) := hBridge9.trans hBridge8
  have hInt11 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27793505344804472820901226155626396865002957460321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9418795868348490822961 : Int) * (9418795868348490822961 : Int) * (27793505344804472820901226155626396865002957460321 : Int) = (88713715609618601270803418503984035044807521 : Int) * 5271954603826219672515889 * 5271954603826219672515889 := rfl
  have hBridge15 : (q11EdgeS001G024082F03LogP1 * (q11EdgeS001G024082F03LogY ^ 2)) = N3.frac (88713715609618601270803418503984035044807521) (27793505344804472820901226155626396865002957460321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27793505344804472820901226155626396865002957460321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27793505344804472820901226155626396865002957460321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88713715609618601270803418503984035044807521 : Int) * 27793505344804472820901226155626396865002957460321 = (88713715609618601270803418503984035044807521 : Int) * 27793505344804472820901226155626396865002957460321 := rfl
  have hBridge19 : (q11EdgeS001G024082F03LogP1 * (q11EdgeS001G024082F03LogY ^ 2)) = q11EdgeS001G024082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F03LogY ^ 2) 1 q11EdgeS001G024082F03LogP1 q11EdgeS001G024082F03LogP2 q11EdgeS001G024082F03LogP1_exact hBridge19
theorem q11EdgeS001G024082F03LogP3_exact : (q11EdgeS001G024082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G024082F03LogP3 := by
  have hBridge1 : q11EdgeS001G024082F03LogP3 = N3.frac (835576378049718698466106885409795574554105765480093665503132289681) (146526098459010583507191575956542337798558486424097003851748880355959540369) := rfl
  have hBridge2 : q11EdgeS001G024082F03LogP2 = N3.frac (88713715609618601270803418503984035044807521) (27793505344804472820901226155626396865002957460321) := rfl
  have hBridge3 : q11EdgeS001G024082F03LogY = N3.frac (97050481031) (2296073736583) := rfl
  have hInt4 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97050481031 : Int) * (97050481031 : Int) * (5271954603826219672515889 : Int) = (9418795868348490822961 : Int) * 2296073736583 * 2296073736583 := rfl
  have hBridge8 : (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) = N3.frac (9418795868348490822961) (5271954603826219672515889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F03LogY ^ 2) = (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) := pow_two q11EdgeS001G024082F03LogY
  have hBridge10 : (q11EdgeS001G024082F03LogY ^ 2) = N3.frac (9418795868348490822961) (5271954603826219672515889) := hBridge9.trans hBridge8
  have hInt11 : (27793505344804472820901226155626396865002957460321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146526098459010583507191575956542337798558486424097003851748880355959540369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88713715609618601270803418503984035044807521 : Int) * (9418795868348490822961 : Int) * (146526098459010583507191575956542337798558486424097003851748880355959540369 : Int) = (835576378049718698466106885409795574554105765480093665503132289681 : Int) * 27793505344804472820901226155626396865002957460321 * 5271954603826219672515889 := rfl
  have hBridge15 : (q11EdgeS001G024082F03LogP2 * (q11EdgeS001G024082F03LogY ^ 2)) = N3.frac (835576378049718698466106885409795574554105765480093665503132289681) (146526098459010583507191575956542337798558486424097003851748880355959540369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146526098459010583507191575956542337798558486424097003851748880355959540369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146526098459010583507191575956542337798558486424097003851748880355959540369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (835576378049718698466106885409795574554105765480093665503132289681 : Int) * 146526098459010583507191575956542337798558486424097003851748880355959540369 = (835576378049718698466106885409795574554105765480093665503132289681 : Int) * 146526098459010583507191575956542337798558486424097003851748880355959540369 := rfl
  have hBridge19 : (q11EdgeS001G024082F03LogP2 * (q11EdgeS001G024082F03LogY ^ 2)) = q11EdgeS001G024082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F03LogY ^ 2) 2 q11EdgeS001G024082F03LogP2 q11EdgeS001G024082F03LogP3 q11EdgeS001G024082F03LogP2_exact hBridge19
theorem q11EdgeS001G024082F03LogP4_exact : (q11EdgeS001G024082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G024082F03LogP4 := by
  have hBridge1 : q11EdgeS001G024082F03LogP4 = N3.frac (7870123337264287075308223595747135441197145509846019401727469257859331465862183938165441) (772478939351674797630289144624678450164410350786914074405430657814112853104256881333901550289423041) := rfl
  have hBridge2 : q11EdgeS001G024082F03LogP3 = N3.frac (835576378049718698466106885409795574554105765480093665503132289681) (146526098459010583507191575956542337798558486424097003851748880355959540369) := rfl
  have hBridge3 : q11EdgeS001G024082F03LogY = N3.frac (97050481031) (2296073736583) := rfl
  have hInt4 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97050481031 : Int) * (97050481031 : Int) * (5271954603826219672515889 : Int) = (9418795868348490822961 : Int) * 2296073736583 * 2296073736583 := rfl
  have hBridge8 : (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) = N3.frac (9418795868348490822961) (5271954603826219672515889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F03LogY ^ 2) = (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) := pow_two q11EdgeS001G024082F03LogY
  have hBridge10 : (q11EdgeS001G024082F03LogY ^ 2) = N3.frac (9418795868348490822961) (5271954603826219672515889) := hBridge9.trans hBridge8
  have hInt11 : (146526098459010583507191575956542337798558486424097003851748880355959540369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (772478939351674797630289144624678450164410350786914074405430657814112853104256881333901550289423041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (835576378049718698466106885409795574554105765480093665503132289681 : Int) * (9418795868348490822961 : Int) * (772478939351674797630289144624678450164410350786914074405430657814112853104256881333901550289423041 : Int) = (7870123337264287075308223595747135441197145509846019401727469257859331465862183938165441 : Int) * 146526098459010583507191575956542337798558486424097003851748880355959540369 * 5271954603826219672515889 := rfl
  have hBridge15 : (q11EdgeS001G024082F03LogP3 * (q11EdgeS001G024082F03LogY ^ 2)) = N3.frac (7870123337264287075308223595747135441197145509846019401727469257859331465862183938165441) (772478939351674797630289144624678450164410350786914074405430657814112853104256881333901550289423041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (772478939351674797630289144624678450164410350786914074405430657814112853104256881333901550289423041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (772478939351674797630289144624678450164410350786914074405430657814112853104256881333901550289423041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7870123337264287075308223595747135441197145509846019401727469257859331465862183938165441 : Int) * 772478939351674797630289144624678450164410350786914074405430657814112853104256881333901550289423041 = (7870123337264287075308223595747135441197145509846019401727469257859331465862183938165441 : Int) * 772478939351674797630289144624678450164410350786914074405430657814112853104256881333901550289423041 := rfl
  have hBridge19 : (q11EdgeS001G024082F03LogP3 * (q11EdgeS001G024082F03LogY ^ 2)) = q11EdgeS001G024082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F03LogY ^ 2) 3 q11EdgeS001G024082F03LogP3 q11EdgeS001G024082F03LogP4 q11EdgeS001G024082F03LogP3_exact hBridge19
theorem q11EdgeS001G024082F03LogP5_exact : (q11EdgeS001G024082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G024082F03LogP5 := by
  have hBridge1 : q11EdgeS001G024082F03LogP5 = N3.frac (74127085172417903287486704391272340289996948911093563919008824737720476362616347473960218149217818470659490801) (4072473900673857081422658379716966296750823884343504533804631224564979002333313679534535225971700822829091469881522715198449) := rfl
  have hBridge2 : q11EdgeS001G024082F03LogP4 = N3.frac (7870123337264287075308223595747135441197145509846019401727469257859331465862183938165441) (772478939351674797630289144624678450164410350786914074405430657814112853104256881333901550289423041) := rfl
  have hBridge3 : q11EdgeS001G024082F03LogY = N3.frac (97050481031) (2296073736583) := rfl
  have hInt4 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97050481031 : Int) * (97050481031 : Int) * (5271954603826219672515889 : Int) = (9418795868348490822961 : Int) * 2296073736583 * 2296073736583 := rfl
  have hBridge8 : (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) = N3.frac (9418795868348490822961) (5271954603826219672515889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F03LogY ^ 2) = (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) := pow_two q11EdgeS001G024082F03LogY
  have hBridge10 : (q11EdgeS001G024082F03LogY ^ 2) = N3.frac (9418795868348490822961) (5271954603826219672515889) := hBridge9.trans hBridge8
  have hInt11 : (772478939351674797630289144624678450164410350786914074405430657814112853104256881333901550289423041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4072473900673857081422658379716966296750823884343504533804631224564979002333313679534535225971700822829091469881522715198449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7870123337264287075308223595747135441197145509846019401727469257859331465862183938165441 : Int) * (9418795868348490822961 : Int) * (4072473900673857081422658379716966296750823884343504533804631224564979002333313679534535225971700822829091469881522715198449 : Int) = (74127085172417903287486704391272340289996948911093563919008824737720476362616347473960218149217818470659490801 : Int) * 772478939351674797630289144624678450164410350786914074405430657814112853104256881333901550289423041 * 5271954603826219672515889 := rfl
  have hBridge15 : (q11EdgeS001G024082F03LogP4 * (q11EdgeS001G024082F03LogY ^ 2)) = N3.frac (74127085172417903287486704391272340289996948911093563919008824737720476362616347473960218149217818470659490801) (4072473900673857081422658379716966296750823884343504533804631224564979002333313679534535225971700822829091469881522715198449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4072473900673857081422658379716966296750823884343504533804631224564979002333313679534535225971700822829091469881522715198449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4072473900673857081422658379716966296750823884343504533804631224564979002333313679534535225971700822829091469881522715198449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74127085172417903287486704391272340289996948911093563919008824737720476362616347473960218149217818470659490801 : Int) * 4072473900673857081422658379716966296750823884343504533804631224564979002333313679534535225971700822829091469881522715198449 = (74127085172417903287486704391272340289996948911093563919008824737720476362616347473960218149217818470659490801 : Int) * 4072473900673857081422658379716966296750823884343504533804631224564979002333313679534535225971700822829091469881522715198449 := rfl
  have hBridge19 : (q11EdgeS001G024082F03LogP4 * (q11EdgeS001G024082F03LogY ^ 2)) = q11EdgeS001G024082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F03LogY ^ 2) 4 q11EdgeS001G024082F03LogP4 q11EdgeS001G024082F03LogP5 q11EdgeS001G024082F03LogP4_exact hBridge19
theorem q11EdgeS001G024082F03LogP6_exact : (q11EdgeS001G024082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G024082F03LogP6 := by
  have hBridge1 : q11EdgeS001G024082F03LogP6 = N3.frac (698187883554686423968839443120319722972773414549952633323960274007783648187472147043777859086543725984017697048728042649645699081761) (21469897529619663694714588898378023861087227076497404761459236721183529256830433484869279997540020968548892635261226375131508009928267819709740656161) := rfl
  have hBridge2 : q11EdgeS001G024082F03LogP5 = N3.frac (74127085172417903287486704391272340289996948911093563919008824737720476362616347473960218149217818470659490801) (4072473900673857081422658379716966296750823884343504533804631224564979002333313679534535225971700822829091469881522715198449) := rfl
  have hBridge3 : q11EdgeS001G024082F03LogY = N3.frac (97050481031) (2296073736583) := rfl
  have hInt4 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97050481031 : Int) * (97050481031 : Int) * (5271954603826219672515889 : Int) = (9418795868348490822961 : Int) * 2296073736583 * 2296073736583 := rfl
  have hBridge8 : (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) = N3.frac (9418795868348490822961) (5271954603826219672515889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F03LogY ^ 2) = (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) := pow_two q11EdgeS001G024082F03LogY
  have hBridge10 : (q11EdgeS001G024082F03LogY ^ 2) = N3.frac (9418795868348490822961) (5271954603826219672515889) := hBridge9.trans hBridge8
  have hInt11 : (4072473900673857081422658379716966296750823884343504533804631224564979002333313679534535225971700822829091469881522715198449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21469897529619663694714588898378023861087227076497404761459236721183529256830433484869279997540020968548892635261226375131508009928267819709740656161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74127085172417903287486704391272340289996948911093563919008824737720476362616347473960218149217818470659490801 : Int) * (9418795868348490822961 : Int) * (21469897529619663694714588898378023861087227076497404761459236721183529256830433484869279997540020968548892635261226375131508009928267819709740656161 : Int) = (698187883554686423968839443120319722972773414549952633323960274007783648187472147043777859086543725984017697048728042649645699081761 : Int) * 4072473900673857081422658379716966296750823884343504533804631224564979002333313679534535225971700822829091469881522715198449 * 5271954603826219672515889 := rfl
  have hBridge15 : (q11EdgeS001G024082F03LogP5 * (q11EdgeS001G024082F03LogY ^ 2)) = N3.frac (698187883554686423968839443120319722972773414549952633323960274007783648187472147043777859086543725984017697048728042649645699081761) (21469897529619663694714588898378023861087227076497404761459236721183529256830433484869279997540020968548892635261226375131508009928267819709740656161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21469897529619663694714588898378023861087227076497404761459236721183529256830433484869279997540020968548892635261226375131508009928267819709740656161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21469897529619663694714588898378023861087227076497404761459236721183529256830433484869279997540020968548892635261226375131508009928267819709740656161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (698187883554686423968839443120319722972773414549952633323960274007783648187472147043777859086543725984017697048728042649645699081761 : Int) * 21469897529619663694714588898378023861087227076497404761459236721183529256830433484869279997540020968548892635261226375131508009928267819709740656161 = (698187883554686423968839443120319722972773414549952633323960274007783648187472147043777859086543725984017697048728042649645699081761 : Int) * 21469897529619663694714588898378023861087227076497404761459236721183529256830433484869279997540020968548892635261226375131508009928267819709740656161 := rfl
  have hBridge19 : (q11EdgeS001G024082F03LogP5 * (q11EdgeS001G024082F03LogY ^ 2)) = q11EdgeS001G024082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F03LogY ^ 2) 5 q11EdgeS001G024082F03LogP5 q11EdgeS001G024082F03LogP6 q11EdgeS001G024082F03LogP5_exact hBridge19
def q11EdgeS001G024082F03LogPositive : QI := ⟨((975905171621 : Rat) / 274877906944), ((1951810343243 : Rat) / 549755813888)⟩
theorem q11EdgeS001G024082F03LogPositive_exact : logPos q11EdgeS001G024082F03LogArgument q11EdgeS001G024082F03LogK = q11EdgeS001G024082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G024082F03LogArgument q11EdgeS001G024082F03LogK q11EdgeS001G024082F03LogDown q11EdgeS001G024082F03LogUp q11EdgeS001G024082F03LogY q11EdgeS001G024082F03LogH0 q11EdgeS001G024082F03LogP6 q11EdgeS001G024082F03LogPositive
    q11EdgeS001G024082F03LogDown_exact q11EdgeS001G024082F03LogUp_exact q11EdgeS001G024082F03LogY_exact q11EdgeS001G024082F03LogH0_exact q11EdgeS001G024082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F03LogDown = N3.frac (1196562108807) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G024082F03LogUp = N3.frac (149570263601) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G024082F03LogY = N3.frac (97050481031) (2296073736583) := rfl
  have hBridge7 : q11EdgeS001G024082F03LogH0 = N3.frac (2017076379904660856043276266898489005761753259622241758005765689089129148988113218200222974261768547101046210703396147588068596) (2015874580833559255304215897959898316891657822750034744233292456159664606154990271369594936855991907300400277591353744023232255) := rfl
  have hBridge8 : q11EdgeS001G024082F03LogP6 = N3.frac (698187883554686423968839443120319722972773414549952633323960274007783648187472147043777859086543725984017697048728042649645699081761) (21469897529619663694714588898378023861087227076497404761459236721183529256830433484869279997540020968548892635261226375131508009928267819709740656161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1196562108807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196562108806 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G024082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2296073736583 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2296073736582 rfl
  have hInt15 : (0 : Int) * 2296073736583 ≤ (97050481031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97050481031 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G024082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2015874580833559255304215897959898316891657822750034744233292456159664606154990271369594936855991907300400277591353744023232255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4628596681297199274129693859221736375156161403063134579984810521283146826702341572815599011682095280768039021620750034172769787299099084665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97050481031 : Int) * (2017076379904660856043276266898489005761753259622241758005765689089129148988113218200222974261768547101046210703396147588068596 : Int) * (4628596681297199274129693859221736375156161403063134579984810521283146826702341572815599011682095280768039021620750034172769787299099084665 : Int) = (195758232946015437997916205055724300456243084428270791961034655397575172142180054727421103723562169608942515312124376988774327678024802476 : Int) * 2296073736583 * 2015874580833559255304215897959898316891657822750034744233292456159664606154990271369594936855991907300400277591353744023232255 := rfl
  have hBridge21 : (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogH0) = N3.frac (195758232946015437997916205055724300456243084428270791961034655397575172142180054727421103723562169608942515312124376988774327678024802476) (4628596681297199274129693859221736375156161403063134579984810521283146826702341572815599011682095280768039021620750034172769787299099084665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4628596681297199274129693859221736375156161403063134579984810521283146826702341572815599011682095280768039021620750034172769787299099084665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4628596681297199274129693859221736375156161403063134579984810521283146826702341572815599011682095280768039021620750034172769787299099084665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (195758232946015437997916205055724300456243084428270791961034655397575172142180054727421103723562169608942515312124376988774327678024802476 : Int) * (4628596681297199274129693859221736375156161403063134579984810521283146826702341572815599011682095280768039021620750034172769787299099084665 : Int) = (391516465892030875995832410111448600912486168856541583922069310795150344284360109454842207447124339217885030624248753977548655356049604952 : Int) * 1 * 4628596681297199274129693859221736375156161403063134579984810521283146826702341572815599011682095280768039021620750034172769787299099084665 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogH0)) = N3.frac (391516465892030875995832410111448600912486168856541583922069310795150344284360109454842207447124339217885030624248753977548655356049604952) (4628596681297199274129693859221736375156161403063134579984810521283146826702341572815599011682095280768039021620750034172769787299099084665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21469897529619663694714588898378023861087227076497404761459236721183529256830433484869279997540020968548892635261226375131508009928267819709740656161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49296467844887942138355153519621558914778082406427607330545885446046991370845954486835449917260576993340226636371133785447234064371592154597698802873457490037863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97050481031 : Int) * (698187883554686423968839443120319722972773414549952633323960274007783648187472147043777859086543725984017697048728042649645699081761 : Int) * (49296467844887942138355153519621558914778082406427607330545885446046991370845954486835449917260576993340226636371133785447234064371592154597698802873457490037863 : Int) = (67759469948998131640541076109633192725024321198241277442355505050389969294770243138513005839856402865963971316595885585847198897605180048575591 : Int) * 2296073736583 * 21469897529619663694714588898378023861087227076497404761459236721183529256830433484869279997540020968548892635261226375131508009928267819709740656161 := rfl
  have hBridge31 : (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogP6) = N3.frac (67759469948998131640541076109633192725024321198241277442355505050389969294770243138513005839856402865963971316595885585847198897605180048575591) (49296467844887942138355153519621558914778082406427607330545885446046991370845954486835449917260576993340226636371133785447234064371592154597698802873457490037863) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2296073736583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (97050481031 : Int) * (97050481031 : Int) * (5271954603826219672515889 : Int) = (9418795868348490822961 : Int) * 2296073736583 * 2296073736583 := rfl
  have hBridge36 : (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) = N3.frac (9418795868348490822961) (5271954603826219672515889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G024082F03LogY ^ 2) = (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogY) := pow_two q11EdgeS001G024082F03LogY
  have hBridge38 : (q11EdgeS001G024082F03LogY ^ 2) = N3.frac (9418795868348490822961) (5271954603826219672515889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5271954603826219672515889 - (9418795868348490822961 : Int) * 1) * (5271954603826219672515889 : Int) = (5262535807957871181692928 : Int) * 1 * 5271954603826219672515889 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G024082F03LogY ^ 2)) = N3.frac (5262535807957871181692928) (5271954603826219672515889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49296467844887942138355153519621558914778082406427607330545885446046991370845954486835449917260576993340226636371133785447234064371592154597698802873457490037863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5271954603826219672515889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49208395506912076286093001652491440666058580746091708958329052991427508879761463694683333796529925611591621429420410651387197459680337749032450430894288222027776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5262535807957871181692928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (67759469948998131640541076109633192725024321198241277442355505050389969294770243138513005839856402865963971316595885585847198897605180048575591 : Int) * 5271954603826219672515889 * (49208395506912076286093001652491440666058580746091708958329052991427508879761463694683333796529925611591621429420410651387197459680337749032450430894288222027776 : Int) = (67759469948998131640541076109633192725024321198241277442355505050389969294770243138513005839856402865963971316595885585847198897605180048575591 : Int) * 49296467844887942138355153519621558914778082406427607330545885446046991370845954486835449917260576993340226636371133785447234064371592154597698802873457490037863 * (5262535807957871181692928 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogP6) / ((1 : Rat) - (q11EdgeS001G024082F03LogY ^ 2))) = N3.frac (67759469948998131640541076109633192725024321198241277442355505050389969294770243138513005839856402865963971316595885585847198897605180048575591) (49208395506912076286093001652491440666058580746091708958329052991427508879761463694683333796529925611591621429420410651387197459680337749032450430894288222027776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49208395506912076286093001652491440666058580746091708958329052991427508879761463694683333796529925611591621429420410651387197459680337749032450430894288222027776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24604197753456038143046500826245720333029290373045854479164526495713754439880731847341666898264962805795810714710205325693598729840168874516225215447144111013888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (67759469948998131640541076109633192725024321198241277442355505050389969294770243138513005839856402865963971316595885585847198897605180048575591 : Int) * (24604197753456038143046500826245720333029290373045854479164526495713754439880731847341666898264962805795810714710205325693598729840168874516225215447144111013888 : Int) = (67759469948998131640541076109633192725024321198241277442355505050389969294770243138513005839856402865963971316595885585847198897605180048575591 : Int) * 1 * 49208395506912076286093001652491440666058580746091708958329052991427508879761463694683333796529925611591621429420410651387197459680337749032450430894288222027776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogP6) / ((1 : Rat) - (q11EdgeS001G024082F03LogY ^ 2)))) = N3.frac (67759469948998131640541076109633192725024321198241277442355505050389969294770243138513005839856402865963971316595885585847198897605180048575591) (24604197753456038143046500826245720333029290373045854479164526495713754439880731847341666898264962805795810714710205325693598729840168874516225215447144111013888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G024082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G024082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G024082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G024082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((149570263601 : Int) * 1099511627776 - (1196562108807 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G024082F03LogUp - q11EdgeS001G024082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1196562108807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1196562108807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1196562108807 : Int) = (1 : Int) * 1099511627776 * (1196562108807 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G024082F03LogUp - q11EdgeS001G024082F03LogDown) / q11EdgeS001G024082F03LogDown) = N3.frac (1) (1196562108807) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4628596681297199274129693859221736375156161403063134579984810521283146826702341572815599011682095280768039021620750034172769787299099084665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24604197753456038143046500826245720333029290373045854479164526495713754439880731847341666898264962805795810714710205325693598729840168874516225215447144111013888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1353230876440082097867557545443514618316610970517521996354048957264256494193440251603791679404572954318769589309061292913147930141209288098392386849592926105763840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((391516465892030875995832410111448600912486168856541583922069310795150344284360109454842207447124339217885030624248753977548655356049604952 : Int) * 24604197753456038143046500826245720333029290373045854479164526495713754439880731847341666898264962805795810714710205325693598729840168874516225215447144111013888 - (67759469948998131640541076109633192725024321198241277442355505050389969294770243138513005839856402865963971316595885585847198897605180048575591 : Int) * 4628596681297199274129693859221736375156161403063134579984810521283146826702341572815599011682095280768039021620750034172769787299099084665) * (1353230876440082097867557545443514618316610970517521996354048957264256494193440251603791679404572954318769589309061292913147930141209288098392386849592926105763840 : Int) = (114464967842329386312889341490593472855550875650749121896787521217605247231779512163630851113330291140433747444109050983860712732035503818132980715743565604574687 : Int) * 4628596681297199274129693859221736375156161403063134579984810521283146826702341572815599011682095280768039021620750034172769787299099084665 * 24604197753456038143046500826245720333029290373045854479164526495713754439880731847341666898264962805795810714710205325693598729840168874516225215447144111013888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogP6) / ((1 : Rat) - (q11EdgeS001G024082F03LogY ^ 2))))) = N3.frac (114464967842329386312889341490593472855550875650749121896787521217605247231779512163630851113330291140433747444109050983860712732035503818132980715743565604574687) (1353230876440082097867557545443514618316610970517521996354048957264256494193440251603791679404572954318769589309061292913147930141209288098392386849592926105763840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G024082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1353230876440082097867557545443514618316610970517521996354048957264256494193440251603791679404572954318769589309061292913147930141209288098392386849592926105763840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (25810830620576517064429427060003559461910457048750343253212908883366708644741826088023980701533755384803191934758401735556562998603997957198951470367296716800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((114464967842329386312889341490593472855550875650749121896787521217605247231779512163630851113330291140433747444109050983860712732035503818132980715743565604574687 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1353230876440082097867557545443514618316610970517521996354048957264256494193440251603791679404572954318769589309061292913147930141209288098392386849592926105763840) * (25810830620576517064429427060003559461910457048750343253212908883366708644741826088023980701533755384803191934758401735556562998603997957198951470367296716800000000000000000000 : Int) = (91636768362004518908389974609503239366099095149106094579447492544341320271427698116873017849483236602117002546208289905840583433980370297360170073339629611382102746082072282403 : Int) * 1353230876440082097867557545443514618316610970517521996354048957264256494193440251603791679404572954318769589309061292913147930141209288098392386849592926105763840 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogP6) / ((1 : Rat) - (q11EdgeS001G024082F03LogY ^ 2))))) + ((q11EdgeS001G024082F03LogK : Rat) * L2.lo)) = N3.frac (91636768362004518908389974609503239366099095149106094579447492544341320271427698116873017849483236602117002546208289905840583433980370297360170073339629611382102746082072282403) (25810830620576517064429427060003559461910457048750343253212908883366708644741826088023980701533755384803191934758401735556562998603997957198951470367296716800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4628596681297199274129693859221736375156161403063134579984810521283146826702341572815599011682095280768039021620750034172769787299099084665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24604197753456038143046500826245720333029290373045854479164526495713754439880731847341666898264962805795810714710205325693598729840168874516225215447144111013888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1353230876440082097867557545443514618316610970517521996354048957264256494193440251603791679404572954318769589309061292913147930141209288098392386849592926105763840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((391516465892030875995832410111448600912486168856541583922069310795150344284360109454842207447124339217885030624248753977548655356049604952 : Int) * 24604197753456038143046500826245720333029290373045854479164526495713754439880731847341666898264962805795810714710205325693598729840168874516225215447144111013888 + (67759469948998131640541076109633192725024321198241277442355505050389969294770243138513005839856402865963971316595885585847198897605180048575591 : Int) * 4628596681297199274129693859221736375156161403063134579984810521283146826702341572815599011682095280768039021620750034172769787299099084665) * (1353230876440082097867557545443514618316610970517521996354048957264256494193440251603791679404572954318769589309061292913147930141209288098392386849592926105763840 : Int) = (114464967842329393766431035880387953315069247710400321649462853024145765890885067706527473538057036376864389828313366239897557557582918261324859452313370947889697 : Int) * 4628596681297199274129693859221736375156161403063134579984810521283146826702341572815599011682095280768039021620750034172769787299099084665 * 24604197753456038143046500826245720333029290373045854479164526495713754439880731847341666898264962805795810714710205325693598729840168874516225215447144111013888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogP6) / ((1 : Rat) - (q11EdgeS001G024082F03LogY ^ 2))))) = N3.frac (114464967842329393766431035880387953315069247710400321649462853024145765890885067706527473538057036376864389828313366239897557557582918261324859452313370947889697) (1353230876440082097867557545443514618316610970517521996354048957264256494193440251603791679404572954318769589309061292913147930141209288098392386849592926105763840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1353230876440082097867557545443514618316610970517521996354048957264256494193440251603791679404572954318769589309061292913147930141209288098392386849592926105763840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1196562108807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1353230876440082097867557545443514618316610970517521996354048957264256494193440251603791679404572954318769589309061292913147930141209288098392386849592926105763840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((114464967842329393766431035880387953315069247710400321649462853024145765890885067706527473538057036376864389828313366239897557557582918261324859452313370947889697 : Int) * 1196562108807 + (1 : Int) * 1353230876440082097867557545443514618316610970517521996354048957264256494193440251603791679404572954318769589309061292913147930141209288098392386849592926105763840) * (1353230876440082097867557545443514618316610970517521996354048957264256494193440251603791679404572954318769589309061292913147930141209288098392386849592926105763840 : Int) = (114464967843460326182291408117971994501933568321593455167346793276264888798798615230888162552491977554824184810978164980372605852652098202313247391237443345590817 : Int) * 1353230876440082097867557545443514618316610970517521996354048957264256494193440251603791679404572954318769589309061292913147930141209288098392386849592926105763840 * 1196562108807 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogP6) / ((1 : Rat) - (q11EdgeS001G024082F03LogY ^ 2))))) + ((q11EdgeS001G024082F03LogUp - q11EdgeS001G024082F03LogDown) / q11EdgeS001G024082F03LogDown)) = N3.frac (114464967843460326182291408117971994501933568321593455167346793276264888798798615230888162552491977554824184810978164980372605852652098202313247391237443345590817) (1353230876440082097867557545443514618316610970517521996354048957264256494193440251603791679404572954318769589309061292913147930141209288098392386849592926105763840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G024082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1353230876440082097867557545443514618316610970517521996354048957264256494193440251603791679404572954318769589309061292913147930141209288098392386849592926105763840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (25810830620576517064429427060003559461910457048750343253212908883366708644741826088023980701533755384803191934758401735556562998603997957198951470367296716800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((114464967843460326182291408117971994501933568321593455167346793276264888798798615230888162552491977554824184810978164980372605852652098202313247391237443345590817 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1353230876440082097867557545443514618316610970517521996354048957264256494193440251603791679404572954318769589309061292913147930141209288098392386849592926105763840) * (25810830620576517064429427060003559461910457048750343253212908883366708644741826088023980701533755384803191934758401735556562998603997957198951470367296716800000000000000000000 : Int) = (91636768362026089874656000553442046512852796938925085408193188171768368984135014474553883974783241326093317010088675853413401066029204160594613858553098624243508918534006422237 : Int) * 1353230876440082097867557545443514618316610970517521996354048957264256494193440251603791679404572954318769589309061292913147930141209288098392386849592926105763840 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogP6) / ((1 : Rat) - (q11EdgeS001G024082F03LogY ^ 2))))) + ((q11EdgeS001G024082F03LogUp - q11EdgeS001G024082F03LogDown) / q11EdgeS001G024082F03LogDown)) + ((q11EdgeS001G024082F03LogK : Rat) * L2.hi)) = N3.frac (91636768362026089874656000553442046512852796938925085408193188171768368984135014474553883974783241326093317010088675853413401066029204160594613858553098624243508918534006422237) (25810830620576517064429427060003559461910457048750343253212908883366708644741826088023980701533755384803191934758401735556562998603997957198951470367296716800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (25810830620576517064429427060003559461910457048750343253212908883366708644741826088023980701533755384803191934758401735556562998603997957198951470367296716800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3903620686484 : Int) * 25810830620576517064429427060003559461910457048750343253212908883366708644741826088023980701533755384803191934758401735556562998603997957198951470367296716800000000000000000000 ≤ (91636768362004518908389974609503239366099095149106094579447492544341320271427698116873017849483236602117002546208289905840583433980370297360170073339629611382102746082072282403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22694536333891088552316027978166503933335897932909468251855820475710069295869989603250329894641035591409167476122176635164737133817164565669461241530751727178901716214090825728 rfl
  have hInt114 : (91636768362004518908389974609503239366099095149106094579447492544341320271427698116873017849483236602117002546208289905840583433980370297360170073339629611382102746082072282403 : Int) * 1099511627776 < ((3903620686484 : Int)+1) * 25810830620576517064429427060003559461910457048750343253212908883366708644741826088023980701533755384803191934758401735556562998603997957198951470367296716800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3116294286685428512113399081837055528574559115840875001357088407656639348871836484773650806892719793394024458636225100391825864786833391529490228836544989621098283785909174271 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogP6) / ((1 : Rat) - (q11EdgeS001G024082F03LogY ^ 2))))) + ((q11EdgeS001G024082F03LogK : Rat) * L2.lo))) = N3.frac (3903620686484) 1099511627776 := root129_rdn_cert (3903620686484 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (25810830620576517064429427060003559461910457048750343253212908883366708644741826088023980701533755384803191934758401735556562998603997957198951470367296716800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3903620686486 : Int)-1) * 25810830620576517064429427060003559461910457048750343253212908883366708644741826088023980701533755384803191934758401735556562998603997957198951470367296716800000000000000000000 < (91636768362026089874656000553442046512852796938925085408193188171768368984135014474553883974783241326093317010088675853413401066029204160594613858553098624243508918534006422237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20601233945173941754691367781067713548988671395954176664402872392810144949408717273372519592794371656981886116268685804415321022707013198498743742144035171298776924641833254911 rfl
  have hInt118 : (91636768362026089874656000553442046512852796938925085408193188171768368984135014474553883974783241326093317010088675853413401066029204160594613858553098624243508918534006422237 : Int) * 1099511627776 ≤ (3903620686486 : Int) * 25810830620576517064429427060003559461910457048750343253212908883366708644741826088023980701533755384803191934758401735556562998603997957198951470367296716800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5209596675402575309738059278935845912921785652796166588810036490556563695333108814651461108739383727821305818489715931141241975896984758700207728223261545501223075358166745088 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogP6) / ((1 : Rat) - (q11EdgeS001G024082F03LogY ^ 2))))) + ((q11EdgeS001G024082F03LogUp - q11EdgeS001G024082F03LogDown) / q11EdgeS001G024082F03LogDown)) + ((q11EdgeS001G024082F03LogK : Rat) * L2.hi))) = N3.frac (3903620686486) 1099511627776 := root129_rup_cert (3903620686486 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G024082F03LogPositive.lo = N3.frac (975905171621) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G024082F03LogPositive.hi = N3.frac (1951810343243) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3903620686484 : Int) * 274877906944 = (975905171621 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogP6) / ((1 : Rat) - (q11EdgeS001G024082F03LogY ^ 2))))) + ((q11EdgeS001G024082F03LogK : Rat) * L2.lo))) = q11EdgeS001G024082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3903620686486 : Int) * 549755813888 = (1951810343243 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G024082F03LogY * q11EdgeS001G024082F03LogP6) / ((1 : Rat) - (q11EdgeS001G024082F03LogY ^ 2))))) + ((q11EdgeS001G024082F03LogUp - q11EdgeS001G024082F03LogDown) / q11EdgeS001G024082F03LogDown)) + ((q11EdgeS001G024082F03LogK : Rat) * L2.hi))) = q11EdgeS001G024082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G024082F03LogValue : QI := ⟨((975905171621 : Rat) / 274877906944), ((1951810343243 : Rat) / 549755813888)⟩
theorem q11EdgeS001G024082F03LogValue_exact : logI q11EdgeS001G024082F03LogArgument = q11EdgeS001G024082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G024082F03LogArgument q11EdgeS001G024082F03LogK q11EdgeS001G024082F03LogPositive q11EdgeS001G024082F03LogValue q11EdgeS001G024082F03LogK_exact q11EdgeS001G024082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F03LogArgument = N3.frac (54680446013697308679313773953808012152108041) (1570169910151305226732974699985476025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570169910151305226732974699985476025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570169910151305226732974699985476024999999 rfl
  have hInt7 : (0 : Int) * 1570169910151305226732974699985476025000000 < (54680446013697308679313773953808012152108041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54680446013697308679313773953808012152108040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G024082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082F03LogPositive.lo = N3.frac (975905171621) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G024082F03LogPositive.hi = N3.frac (1951810343243) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G024082F03LogValue.lo = N3.frac (975905171621) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G024082F03LogValue.hi = N3.frac (1951810343243) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (975905171621 : Int) * 274877906944 = (975905171621 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G024082F03LogPositive.lo = q11EdgeS001G024082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1951810343243 : Int) * 549755813888 = (1951810343243 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G024082F03LogPositive.hi = q11EdgeS001G024082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G024082F03AtanMagnitude : Rat := ((7393264485001834578429 : Rat) / 141726033275000000000)
def q11EdgeS001G024082F03AtanReduced : Rat := ((141726033275000000000 : Rat) / 7393264485001834578429)
def q11EdgeS001G024082F03AtanRatio : Rat := ((141726033275000000000 : Rat) / 7393264485001834578429)
def q11EdgeS001G024082F03AtanDown : Rat := ((10538607259 : Rat) / 549755813888)
def q11EdgeS001G024082F03AtanUp : Rat := ((21077214519 : Rat) / 1099511627776)
def q11EdgeS001G024082F03AtanIndex : Nat := 0
theorem q11EdgeS001G024082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G024082F03AtanArgument = q11EdgeS001G024082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G024082F03AtanArgument = N3.frac (7393264485001834578429) (141726033275000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt5 : (0 : Int) * 141726033275000000000 ≤ (7393264485001834578429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7393264485001834578429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G024082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G024082F03AtanMagnitude = N3.frac (7393264485001834578429) (141726033275000000000) := rfl
  have hInt8 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7393264485001834578429 : Int) * 141726033275000000000 = (7393264485001834578429 : Int) * 141726033275000000000 := rfl
  have hBridge11 : q11EdgeS001G024082F03AtanArgument = q11EdgeS001G024082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G024082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G024082F03AtanMagnitude = q11EdgeS001G024082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G024082F03AtanMagnitude = N3.frac (7393264485001834578429) (141726033275000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt5 : (1 : Int) * 141726033275000000000 < (7393264485001834578429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7251538451726834578428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G024082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7393264485001834578429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7393264485001834578429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 141726033275000000000 * (7393264485001834578429 : Int) = (141726033275000000000 : Int) * 1 * (7393264485001834578429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G024082F03AtanMagnitude) = N3.frac (141726033275000000000) (7393264485001834578429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G024082F03AtanReduced = N3.frac (141726033275000000000) (7393264485001834578429) := rfl
  have hInt14 : (7393264485001834578429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7393264485001834578429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (141726033275000000000 : Int) * 7393264485001834578429 = (141726033275000000000 : Int) * 7393264485001834578429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G024082F03AtanMagnitude) = q11EdgeS001G024082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G024082F03AtanIndex_exact : atIdx q11EdgeS001G024082F03AtanReduced = q11EdgeS001G024082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G024082F03AtanReduced = N3.frac (141726033275000000000) (7393264485001834578429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7393264485001834578429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7393264485001834578428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (141726033275000000000 : Int) * 8 < (1 : Int) * 7393264485001834578429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6259456218801834578428 rfl
  have hBridge13 : q11EdgeS001G024082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G024082F03AtanIndex]
theorem q11EdgeS001G024082F03AtanRatio_exact : (q11EdgeS001G024082F03AtanReduced - (q11EdgeS001G024082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G024082F03AtanReduced * ((q11EdgeS001G024082F03AtanIndex : Rat) / 4)) = q11EdgeS001G024082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G024082F03AtanReduced = N3.frac (141726033275000000000) (7393264485001834578429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G024082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G024082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G024082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G024082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7393264485001834578429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7393264485001834578429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((141726033275000000000 : Int) * 1 - (0 : Int) * 7393264485001834578429) * (7393264485001834578429 : Int) = (141726033275000000000 : Int) * 7393264485001834578429 * 1 := rfl
  have hBridge16 : (q11EdgeS001G024082F03AtanReduced - ((q11EdgeS001G024082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (141726033275000000000) (7393264485001834578429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7393264485001834578429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141726033275000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7393264485001834578429 * 1 := rfl
  have hBridge22 : (q11EdgeS001G024082F03AtanReduced * ((q11EdgeS001G024082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G024082F03AtanReduced * ((q11EdgeS001G024082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7393264485001834578429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7393264485001834578429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (141726033275000000000 : Int) * 1 * (7393264485001834578429 : Int) = (141726033275000000000 : Int) * 7393264485001834578429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082F03AtanReduced - ((q11EdgeS001G024082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082F03AtanReduced * ((q11EdgeS001G024082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (141726033275000000000) (7393264485001834578429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G024082F03AtanRatio = N3.frac (141726033275000000000) (7393264485001834578429) := rfl
  have hInt35 : (7393264485001834578429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7393264485001834578429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (141726033275000000000 : Int) * 7393264485001834578429 = (141726033275000000000 : Int) * 7393264485001834578429 := rfl
  have hBridge38 : ((q11EdgeS001G024082F03AtanReduced - ((q11EdgeS001G024082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082F03AtanReduced * ((q11EdgeS001G024082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G024082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G024082F03AtanDown_exact : rdn q11EdgeS001G024082F03AtanRatio = q11EdgeS001G024082F03AtanDown := by
  have hBridge1 : q11EdgeS001G024082F03AtanRatio = N3.frac (141726033275000000000) (7393264485001834578429) := rfl
  have hInt2 : 0 < (7393264485001834578429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21077214518 : Int) * 7393264485001834578429 ≤ (141726033275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5736329213301871567778 rfl
  have hInt4 : (141726033275000000000 : Int) * 1099511627776 < ((21077214518 : Int)+1) * 7393264485001834578429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1656935271699963010650 rfl
  have hBridge5 : (rdn q11EdgeS001G024082F03AtanRatio) = N3.frac (21077214518) 1099511627776 := root129_rdn_cert (21077214518 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082F03AtanDown = N3.frac (10538607259) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21077214518 : Int) * 549755813888 = (10538607259 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G024082F03AtanRatio) = q11EdgeS001G024082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G024082F03AtanUp_exact : rup q11EdgeS001G024082F03AtanRatio = q11EdgeS001G024082F03AtanUp := by
  have hBridge1 : q11EdgeS001G024082F03AtanRatio = N3.frac (141726033275000000000) (7393264485001834578429) := rfl
  have hInt2 : 0 < (7393264485001834578429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21077214519 : Int)-1) * 7393264485001834578429 < (141726033275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5736329213301871567777 rfl
  have hInt4 : (141726033275000000000 : Int) * 1099511627776 ≤ (21077214519 : Int) * 7393264485001834578429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1656935271699963010651 rfl
  have hBridge5 : (rup q11EdgeS001G024082F03AtanRatio) = N3.frac (21077214519) 1099511627776 := root129_rup_cert (21077214519 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082F03AtanUp = N3.frac (21077214519) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21077214519 : Int) * 1099511627776 = (21077214519 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G024082F03AtanRatio) = q11EdgeS001G024082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G024082F03AtanH0 : Rat := ((8736718826225862989823427708920786487398158577636699902235035647296321954220271397480025665011292913322676147004342829917 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G024082F03AtanH1 : Rat := ((9634848514336573885090493537314899775952573185143209498157460230559207693124361916737116387447003 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G024082F03AtanH2 : Rat := ((19126620605846067142966504619605659714340660864487947224999575091254121517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G024082F03AtanH3 : Rat := ((9040457537326599620008473600736700115944400192079 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G024082F03AtanH4 : Rat := ((3323546443753595203004255 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G024082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082F03AtanP1 : Rat := ((111062242959447493081 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G024082F03AtanP2 : Rat := ((12334821811183344246250187183415542872561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G024082F03AtanP3 : Rat := ((1369932976855136749387045448636363036928783889931328912250441 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G024082F03AtanP4 : Rat := ((152147829113644356936169942778286440678808998907988143758588205050262247486698721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G024082F03AtanP5 : Rat := ((16897879162772068292781749252178806552398675018714428878339603922085938093121322085522362756179049401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G024082F03AtanP6 : Rat := ((1876716361075176640680781554747578488466589749265181642949521195744461326099087360509643354181334210683687632163104694481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G024082F03AtanH6_exact : hsum (-q11EdgeS001G024082F03AtanDown ^ 2) 6 0 = q11EdgeS001G024082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G024082F03AtanDown = N3.frac (10538607259) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10538607259 : Int) * (10538607259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (111062242959447493081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F03AtanDown ^ 2) = (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) := pow_two q11EdgeS001G024082F03AtanDown
  have hBridge8 : (q11EdgeS001G024082F03AtanDown ^ 2) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F03AtanDown ^ 2)) = N3.frac (-111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G024082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G024082F03AtanH5_exact : hsum (-q11EdgeS001G024082F03AtanDown ^ 2) 5 1 = q11EdgeS001G024082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G024082F03AtanDown = N3.frac (10538607259) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10538607259 : Int) * (10538607259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (111062242959447493081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F03AtanDown ^ 2) = (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) := pow_two q11EdgeS001G024082F03AtanDown
  have hBridge8 : (q11EdgeS001G024082F03AtanDown ^ 2) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F03AtanDown ^ 2)) = N3.frac (-111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-111062242959447493081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F03AtanDown ^ 2)) * q11EdgeS001G024082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082F03AtanDown ^ 2)) * q11EdgeS001G024082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082F03AtanDown ^ 2)) * q11EdgeS001G024082F03AtanH6)) = q11EdgeS001G024082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F03AtanDown ^ 2) 5 0 q11EdgeS001G024082F03AtanH6 q11EdgeS001G024082F03AtanH5 q11EdgeS001G024082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6a723cc7428b121f : q11EdgeS001G024082F03AtanH4 = N3.frac (3323546443753595203004255) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G024082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F03AtanH4_exact : hsum (-q11EdgeS001G024082F03AtanDown ^ 2) 4 2 = q11EdgeS001G024082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G024082F03AtanDown = N3.frac (10538607259) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10538607259 : Int) * (10538607259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (111062242959447493081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F03AtanDown ^ 2) = (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) := pow_two q11EdgeS001G024082F03AtanDown
  have hBridge8 : (q11EdgeS001G024082F03AtanDown ^ 2) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F03AtanDown ^ 2)) = N3.frac (-111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F03AtanH4 = N3.frac (3323546443753595203004255) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6a723cc7428b121f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-111062242959447493081 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-111062242959447493081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F03AtanDown ^ 2)) * q11EdgeS001G024082F03AtanH5) = N3.frac (-111062242959447493081) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-111062242959447493081 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323546443753595203004255 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082F03AtanDown ^ 2)) * q11EdgeS001G024082F03AtanH5)) = N3.frac (3323546443753595203004255) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323546443753595203004255 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323546443753595203004255 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082F03AtanDown ^ 2)) * q11EdgeS001G024082F03AtanH5)) = q11EdgeS001G024082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F03AtanDown ^ 2) 4 1 q11EdgeS001G024082F03AtanH5 q11EdgeS001G024082F03AtanH4 q11EdgeS001G024082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5c9e4061cf6c33b1 : q11EdgeS001G024082F03AtanH3 = N3.frac (9040457537326599620008473600736700115944400192079) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G024082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F03AtanH3_exact : hsum (-q11EdgeS001G024082F03AtanDown ^ 2) 3 3 = q11EdgeS001G024082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G024082F03AtanDown = N3.frac (10538607259) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10538607259 : Int) * (10538607259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (111062242959447493081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F03AtanDown ^ 2) = (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) := pow_two q11EdgeS001G024082F03AtanDown
  have hBridge8 : (q11EdgeS001G024082F03AtanDown ^ 2) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F03AtanDown ^ 2)) = N3.frac (-111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F03AtanH3 = N3.frac (9040457537326599620008473600736700115944400192079) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5c9e4061cf6c33b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F03AtanH4 = N3.frac (3323546443753595203004255) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6a723cc7428b121f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-111062242959447493081 : Int) * (3323546443753595203004255 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-369120522623169482403757385043009739526059655 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F03AtanDown ^ 2)) * q11EdgeS001G024082F03AtanH4) = N3.frac (-369120522623169482403757385043009739526059655) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-369120522623169482403757385043009739526059655 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040457537326599620008473600736700115944400192079 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082F03AtanDown ^ 2)) * q11EdgeS001G024082F03AtanH4)) = N3.frac (9040457537326599620008473600736700115944400192079) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9040457537326599620008473600736700115944400192079 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040457537326599620008473600736700115944400192079 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082F03AtanDown ^ 2)) * q11EdgeS001G024082F03AtanH4)) = q11EdgeS001G024082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F03AtanDown ^ 2) 3 2 q11EdgeS001G024082F03AtanH4 q11EdgeS001G024082F03AtanH3 q11EdgeS001G024082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_47ed23595fba7b63 : q11EdgeS001G024082F03AtanH2 = N3.frac (19126620605846067142966504619605659714340660864487947224999575091254121517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G024082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F03AtanH2_exact : hsum (-q11EdgeS001G024082F03AtanDown ^ 2) 2 4 = q11EdgeS001G024082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G024082F03AtanDown = N3.frac (10538607259) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10538607259 : Int) * (10538607259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (111062242959447493081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F03AtanDown ^ 2) = (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) := pow_two q11EdgeS001G024082F03AtanDown
  have hBridge8 : (q11EdgeS001G024082F03AtanDown ^ 2) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F03AtanDown ^ 2)) = N3.frac (-111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F03AtanH2 = N3.frac (19126620605846067142966504619605659714340660864487947224999575091254121517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_47ed23595fba7b63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F03AtanH3 = N3.frac (9040457537326599620008473600736700115944400192079) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5c9e4061cf6c33b1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-111062242959447493081 : Int) * (9040457537326599620008473600736700115944400192079 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1004053491475135160527726125250967970762641273672861182188411423505399 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F03AtanDown ^ 2)) * q11EdgeS001G024082F03AtanH3) = N3.frac (-1004053491475135160527726125250967970762641273672861182188411423505399) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1004053491475135160527726125250967970762641273672861182188411423505399 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19126620605846067142966504619605659714340660864487947224999575091254121517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082F03AtanDown ^ 2)) * q11EdgeS001G024082F03AtanH3)) = N3.frac (19126620605846067142966504619605659714340660864487947224999575091254121517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19126620605846067142966504619605659714340660864487947224999575091254121517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19126620605846067142966504619605659714340660864487947224999575091254121517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082F03AtanDown ^ 2)) * q11EdgeS001G024082F03AtanH3)) = q11EdgeS001G024082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F03AtanDown ^ 2) 2 3 q11EdgeS001G024082F03AtanH3 q11EdgeS001G024082F03AtanH2 q11EdgeS001G024082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cd21703cd2a1a7f3 : q11EdgeS001G024082F03AtanH1 = N3.frac (9634848514336573885090493537314899775952573185143209498157460230559207693124361916737116387447003) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G024082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F03AtanH1_exact : hsum (-q11EdgeS001G024082F03AtanDown ^ 2) 1 5 = q11EdgeS001G024082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G024082F03AtanDown = N3.frac (10538607259) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10538607259 : Int) * (10538607259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (111062242959447493081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F03AtanDown ^ 2) = (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) := pow_two q11EdgeS001G024082F03AtanDown
  have hBridge8 : (q11EdgeS001G024082F03AtanDown ^ 2) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F03AtanDown ^ 2)) = N3.frac (-111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F03AtanH1 = N3.frac (9634848514336573885090493537314899775952573185143209498157460230559207693124361916737116387447003) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cd21703cd2a1a7f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F03AtanH2 = N3.frac (19126620605846067142966504619605659714340660864487947224999575091254121517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_47ed23595fba7b63
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-111062242959447493081 : Int) * (19126620605846067142966504619605659714340660864487947224999575091254121517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-2124245384719650715170801067259178602597609083094991252043898482447710300012439811794590723877 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F03AtanDown ^ 2)) * q11EdgeS001G024082F03AtanH2) = N3.frac (-2124245384719650715170801067259178602597609083094991252043898482447710300012439811794590723877) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-2124245384719650715170801067259178602597609083094991252043898482447710300012439811794590723877 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9634848514336573885090493537314899775952573185143209498157460230559207693124361916737116387447003 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082F03AtanDown ^ 2)) * q11EdgeS001G024082F03AtanH2)) = N3.frac (9634848514336573885090493537314899775952573185143209498157460230559207693124361916737116387447003) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9634848514336573885090493537314899775952573185143209498157460230559207693124361916737116387447003 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9634848514336573885090493537314899775952573185143209498157460230559207693124361916737116387447003 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082F03AtanDown ^ 2)) * q11EdgeS001G024082F03AtanH2)) = q11EdgeS001G024082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F03AtanDown ^ 2) 1 4 q11EdgeS001G024082F03AtanH2 q11EdgeS001G024082F03AtanH1 q11EdgeS001G024082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_35b9e2c0e18b67fa : q11EdgeS001G024082F03AtanH0 = N3.frac (8736718826225862989823427708920786487398158577636699902235035647296321954220271397480025665011292913322676147004342829917) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G024082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F03AtanH0_exact : hsum (-q11EdgeS001G024082F03AtanDown ^ 2) 0 6 = q11EdgeS001G024082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G024082F03AtanDown = N3.frac (10538607259) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10538607259 : Int) * (10538607259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (111062242959447493081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F03AtanDown ^ 2) = (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) := pow_two q11EdgeS001G024082F03AtanDown
  have hBridge8 : (q11EdgeS001G024082F03AtanDown ^ 2) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F03AtanDown ^ 2)) = N3.frac (-111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F03AtanH0 = N3.frac (8736718826225862989823427708920786487398158577636699902235035647296321954220271397480025665011292913322676147004342829917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_35b9e2c0e18b67fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F03AtanH1 = N3.frac (9634848514336573885090493537314899775952573185143209498157460230559207693124361916737116387447003) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cd21703cd2a1a7f3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-111062242959447493081 : Int) * (9634848514336573885090493537314899775952573185143209498157460230559207693124361916737116387447003 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1070067886576720291572223687061310016324402981717550849177898029209305826950027707202019671985979182601676126096686243 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F03AtanDown ^ 2)) * q11EdgeS001G024082F03AtanH1) = N3.frac (-1070067886576720291572223687061310016324402981717550849177898029209305826950027707202019671985979182601676126096686243) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1070067886576720291572223687061310016324402981717550849177898029209305826950027707202019671985979182601676126096686243 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736718826225862989823427708920786487398158577636699902235035647296321954220271397480025665011292913322676147004342829917 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082F03AtanDown ^ 2)) * q11EdgeS001G024082F03AtanH1)) = N3.frac (8736718826225862989823427708920786487398158577636699902235035647296321954220271397480025665011292913322676147004342829917) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736718826225862989823427708920786487398158577636699902235035647296321954220271397480025665011292913322676147004342829917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736718826225862989823427708920786487398158577636699902235035647296321954220271397480025665011292913322676147004342829917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082F03AtanDown ^ 2)) * q11EdgeS001G024082F03AtanH1)) = q11EdgeS001G024082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F03AtanDown ^ 2) 0 5 q11EdgeS001G024082F03AtanH1 q11EdgeS001G024082F03AtanH0 q11EdgeS001G024082F03AtanH1_exact hBridge33
theorem q11EdgeS001G024082F03AtanP0_exact : (q11EdgeS001G024082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G024082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G024082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b041013cfad60511 : q11EdgeS001G024082F03AtanP1 = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G024082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F03AtanP1_exact : (q11EdgeS001G024082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G024082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G024082F03AtanP1 = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b041013cfad60511
  have hBridge2 : q11EdgeS001G024082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082F03AtanDown = N3.frac (10538607259) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10538607259 : Int) * (10538607259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (111062242959447493081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F03AtanDown ^ 2) = (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) := pow_two q11EdgeS001G024082F03AtanDown
  have hBridge10 : (q11EdgeS001G024082F03AtanDown ^ 2) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (111062242959447493081 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (111062242959447493081 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F03AtanP0 * (q11EdgeS001G024082F03AtanDown ^ 2)) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111062242959447493081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (111062242959447493081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F03AtanP0 * (q11EdgeS001G024082F03AtanDown ^ 2)) = q11EdgeS001G024082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F03AtanDown ^ 2) 0 q11EdgeS001G024082F03AtanP0 q11EdgeS001G024082F03AtanP1 q11EdgeS001G024082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_de41db2192b53ec4 : q11EdgeS001G024082F03AtanP2 = N3.frac (12334821811183344246250187183415542872561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G024082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F03AtanP2_exact : (q11EdgeS001G024082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G024082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G024082F03AtanP2 = N3.frac (12334821811183344246250187183415542872561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_de41db2192b53ec4
  have hBridge2 : q11EdgeS001G024082F03AtanP1 = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b041013cfad60511
  have hBridge3 : q11EdgeS001G024082F03AtanDown = N3.frac (10538607259) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10538607259 : Int) * (10538607259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (111062242959447493081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F03AtanDown ^ 2) = (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) := pow_two q11EdgeS001G024082F03AtanDown
  have hBridge10 : (q11EdgeS001G024082F03AtanDown ^ 2) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (111062242959447493081 : Int) * (111062242959447493081 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (12334821811183344246250187183415542872561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F03AtanP1 * (q11EdgeS001G024082F03AtanDown ^ 2)) = N3.frac (12334821811183344246250187183415542872561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12334821811183344246250187183415542872561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (12334821811183344246250187183415542872561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F03AtanP1 * (q11EdgeS001G024082F03AtanDown ^ 2)) = q11EdgeS001G024082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F03AtanDown ^ 2) 1 q11EdgeS001G024082F03AtanP1 q11EdgeS001G024082F03AtanP2 q11EdgeS001G024082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_68fca36a2c1b8799 : q11EdgeS001G024082F03AtanP3 = N3.frac (1369932976855136749387045448636363036928783889931328912250441) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G024082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F03AtanP3_exact : (q11EdgeS001G024082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G024082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G024082F03AtanP3 = N3.frac (1369932976855136749387045448636363036928783889931328912250441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_68fca36a2c1b8799
  have hBridge2 : q11EdgeS001G024082F03AtanP2 = N3.frac (12334821811183344246250187183415542872561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_de41db2192b53ec4
  have hBridge3 : q11EdgeS001G024082F03AtanDown = N3.frac (10538607259) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10538607259 : Int) * (10538607259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (111062242959447493081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F03AtanDown ^ 2) = (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) := pow_two q11EdgeS001G024082F03AtanDown
  have hBridge10 : (q11EdgeS001G024082F03AtanDown ^ 2) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12334821811183344246250187183415542872561 : Int) * (111062242959447493081 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1369932976855136749387045448636363036928783889931328912250441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F03AtanP2 * (q11EdgeS001G024082F03AtanDown ^ 2)) = N3.frac (1369932976855136749387045448636363036928783889931328912250441) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1369932976855136749387045448636363036928783889931328912250441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1369932976855136749387045448636363036928783889931328912250441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F03AtanP2 * (q11EdgeS001G024082F03AtanDown ^ 2)) = q11EdgeS001G024082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F03AtanDown ^ 2) 2 q11EdgeS001G024082F03AtanP2 q11EdgeS001G024082F03AtanP3 q11EdgeS001G024082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_03cb7f28803af231 : q11EdgeS001G024082F03AtanP4 = N3.frac (152147829113644356936169942778286440678808998907988143758588205050262247486698721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G024082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F03AtanP4_exact : (q11EdgeS001G024082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G024082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G024082F03AtanP4 = N3.frac (152147829113644356936169942778286440678808998907988143758588205050262247486698721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_03cb7f28803af231
  have hBridge2 : q11EdgeS001G024082F03AtanP3 = N3.frac (1369932976855136749387045448636363036928783889931328912250441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_68fca36a2c1b8799
  have hBridge3 : q11EdgeS001G024082F03AtanDown = N3.frac (10538607259) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10538607259 : Int) * (10538607259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (111062242959447493081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F03AtanDown ^ 2) = (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) := pow_two q11EdgeS001G024082F03AtanDown
  have hBridge10 : (q11EdgeS001G024082F03AtanDown ^ 2) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1369932976855136749387045448636363036928783889931328912250441 : Int) * (111062242959447493081 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (152147829113644356936169942778286440678808998907988143758588205050262247486698721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F03AtanP3 * (q11EdgeS001G024082F03AtanDown ^ 2)) = N3.frac (152147829113644356936169942778286440678808998907988143758588205050262247486698721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (152147829113644356936169942778286440678808998907988143758588205050262247486698721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (152147829113644356936169942778286440678808998907988143758588205050262247486698721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F03AtanP3 * (q11EdgeS001G024082F03AtanDown ^ 2)) = q11EdgeS001G024082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F03AtanDown ^ 2) 3 q11EdgeS001G024082F03AtanP3 q11EdgeS001G024082F03AtanP4 q11EdgeS001G024082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_17fcb4c675da4cc1 : q11EdgeS001G024082F03AtanP5 = N3.frac (16897879162772068292781749252178806552398675018714428878339603922085938093121322085522362756179049401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G024082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F03AtanP5_exact : (q11EdgeS001G024082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G024082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G024082F03AtanP5 = N3.frac (16897879162772068292781749252178806552398675018714428878339603922085938093121322085522362756179049401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_17fcb4c675da4cc1
  have hBridge2 : q11EdgeS001G024082F03AtanP4 = N3.frac (152147829113644356936169942778286440678808998907988143758588205050262247486698721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_03cb7f28803af231
  have hBridge3 : q11EdgeS001G024082F03AtanDown = N3.frac (10538607259) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10538607259 : Int) * (10538607259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (111062242959447493081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F03AtanDown ^ 2) = (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) := pow_two q11EdgeS001G024082F03AtanDown
  have hBridge10 : (q11EdgeS001G024082F03AtanDown ^ 2) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (152147829113644356936169942778286440678808998907988143758588205050262247486698721 : Int) * (111062242959447493081 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (16897879162772068292781749252178806552398675018714428878339603922085938093121322085522362756179049401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F03AtanP4 * (q11EdgeS001G024082F03AtanDown ^ 2)) = N3.frac (16897879162772068292781749252178806552398675018714428878339603922085938093121322085522362756179049401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16897879162772068292781749252178806552398675018714428878339603922085938093121322085522362756179049401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (16897879162772068292781749252178806552398675018714428878339603922085938093121322085522362756179049401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F03AtanP4 * (q11EdgeS001G024082F03AtanDown ^ 2)) = q11EdgeS001G024082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F03AtanDown ^ 2) 4 q11EdgeS001G024082F03AtanP4 q11EdgeS001G024082F03AtanP5 q11EdgeS001G024082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_11f4138228a62068 : q11EdgeS001G024082F03AtanP6 = N3.frac (1876716361075176640680781554747578488466589749265181642949521195744461326099087360509643354181334210683687632163104694481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G024082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F03AtanP6_exact : (q11EdgeS001G024082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G024082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G024082F03AtanP6 = N3.frac (1876716361075176640680781554747578488466589749265181642949521195744461326099087360509643354181334210683687632163104694481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_11f4138228a62068
  have hBridge2 : q11EdgeS001G024082F03AtanP5 = N3.frac (16897879162772068292781749252178806552398675018714428878339603922085938093121322085522362756179049401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_17fcb4c675da4cc1
  have hBridge3 : q11EdgeS001G024082F03AtanDown = N3.frac (10538607259) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10538607259 : Int) * (10538607259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (111062242959447493081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F03AtanDown ^ 2) = (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanDown) := pow_two q11EdgeS001G024082F03AtanDown
  have hBridge10 : (q11EdgeS001G024082F03AtanDown ^ 2) = N3.frac (111062242959447493081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16897879162772068292781749252178806552398675018714428878339603922085938093121322085522362756179049401 : Int) * (111062242959447493081 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1876716361075176640680781554747578488466589749265181642949521195744461326099087360509643354181334210683687632163104694481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F03AtanP5 * (q11EdgeS001G024082F03AtanDown ^ 2)) = N3.frac (1876716361075176640680781554747578488466589749265181642949521195744461326099087360509643354181334210683687632163104694481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1876716361075176640680781554747578488466589749265181642949521195744461326099087360509643354181334210683687632163104694481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1876716361075176640680781554747578488466589749265181642949521195744461326099087360509643354181334210683687632163104694481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F03AtanP5 * (q11EdgeS001G024082F03AtanDown ^ 2)) = q11EdgeS001G024082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F03AtanDown ^ 2) 5 q11EdgeS001G024082F03AtanP5 q11EdgeS001G024082F03AtanP6 q11EdgeS001G024082F03AtanP5_exact hBridge19
def q11EdgeS001G024082F03AtanSeries : QI := ⟨((361755042242374785942680632082027630900850398927097457869529513161595162026732060194118338803419831244718635388111019252236349008835251775253870223915533981 : Rat) / (45045 * 2 ^ 507)), ((361755042259540211168523732286321422788646310795399335459486620048635774383328482244296344639685930723878721031420903702568940358483449190454825194566138211 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G024082F03AtanShifted : QI := ⟨((361755042242374785942680632082027630900850398927097457869529513161595162026732060194118338803419831244718635388111019252236349008835251775253870223915533981 : Rat) / (45045 * 2 ^ 507)), ((361755042259540211168523732286321422788646310795399335459486620048635774383328482244296344639685930723878721031420903702568940358483449190454825194566138211 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G024082F03AtanPositive : QI := ⟨((558563277629278104003846666553142330209370187588452656910645957147451671275579254781622300499270818313199379277149792807436455830192063006031761225472659879544462151663721 : Rat) / (859165191650390625 * 2 ^ 507)), ((558563277629605508509008162207462285780163952751878204854321575073172018080382193857907621311993161401101045965705603930635996414546936685961713416180069262350397009149847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G024082F03AtanValue : QI := ⟨((1706034192867 : Rat) / 1099511627776), ((1706034192869 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_27ce87f2be12afcf : q11EdgeS001G024082F03AtanSeries.lo = N3.frac (361755042242374785942680632082027630900850398927097457869529513161595162026732060194118338803419831244718635388111019252236349008835251775253870223915533981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21023bf3eae1c14d : q11EdgeS001G024082F03AtanSeries.hi = N3.frac (361755042259540211168523732286321422788646310795399335459486620048635774383328482244296344639685930723878721031420903702568940358483449190454825194566138211) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F03AtanSeries_exact : atser q11EdgeS001G024082F03AtanRatio = q11EdgeS001G024082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G024082F03AtanRatio q11EdgeS001G024082F03AtanDown q11EdgeS001G024082F03AtanUp q11EdgeS001G024082F03AtanH0 q11EdgeS001G024082F03AtanP6 q11EdgeS001G024082F03AtanSeries
    q11EdgeS001G024082F03AtanDown_exact q11EdgeS001G024082F03AtanUp_exact q11EdgeS001G024082F03AtanH0_exact q11EdgeS001G024082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F03AtanDown = N3.frac (10538607259) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G024082F03AtanUp = N3.frac (21077214519) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G024082F03AtanH0 = N3.frac (8736718826225862989823427708920786487398158577636699902235035647296321954220271397480025665011292913322676147004342829917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_35b9e2c0e18b67fa
  have hBridge7 : q11EdgeS001G024082F03AtanP6 = N3.frac (1876716361075176640680781554747578488466589749265181642949521195744461326099087360509643354181334210683687632163104694481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_11f4138228a62068
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (10538607259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10538607259 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G024082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (10538607259 : Int) * (8736718826225862989823427708920786487398158577636699902235035647296321954220271397480025665011292913322676147004342829917 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (92072848441905839278092618381494339532083346009515240654498736996720782270746817834433072780794313813317612652126118451887898567503 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanH0) = N3.frac (92072848441905839278092618381494339532083346009515240654498736996720782270746817834433072780794313813317612652126118451887898567503) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10538607259 : Int) * (1876716361075176640680781554747578488466589749265181642949521195744461326099087360509643354181334210683687632163104694481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (19777976665910921590185719194656136571226250510581033178341370244046940040272608210742077391876516715016145833202617005234443837579 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanP6) = N3.frac (19777976665910921590185719194656136571226250510581033178341370244046940040272608210742077391876516715016145833202617005234443837579) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (19777976665910921590185719194656136571226250510581033178341370244046940040272608210742077391876516715016145833202617005234443837579 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (19777976665910921590185719194656136571226250510581033178341370244046940040272608210742077391876516715016145833202617005234443837579 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanP6) / (13 : Rat)) = N3.frac (19777976665910921590185719194656136571226250510581033178341370244046940040272608210742077391876516715016145833202617005234443837579) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((92072848441905839278092618381494339532083346009515240654498736996720782270746817834433072780794313813317612652126118451887898567503 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (19777976665910921590185719194656136571226250510581033178341370244046940040272608210742077391876516715016145833202617005234443837579 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (361755042242374785942680632082027630900850398927097457869529513161595162026732060194118338803419831244718635388111019252236349008835251775253870223915533981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanH0) - ((q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanP6) / (13 : Rat))) = N3.frac (361755042242374785942680632082027630900850398927097457869529513161595162026732060194118338803419831244718635388111019252236349008835251775253870223915533981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((92072848441905839278092618381494339532083346009515240654498736996720782270746817834433072780794313813317612652126118451887898567503 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (19777976665910921590185719194656136571226250510581033178341370244046940040272608210742077391876516715016145833202617005234443837579 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (361755042242374785942817693460322393587470385961116424895968111077633488586657965889909584097898920419619077984436723513071410899459345911100144919709956451 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanH0) + ((q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanP6) / (13 : Rat))) = N3.frac (361755042242374785942817693460322393587470385961116424895968111077633488586657965889909584097898920419619077984436723513071410899459345911100144919709956451) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21077214519 : Int) * 549755813888 - (10538607259 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G024082F03AtanUp - q11EdgeS001G024082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((361755042242374785942817693460322393587470385961116424895968111077633488586657965889909584097898920419619077984436723513071410899459345911100144919709956451 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (361755042259540211168523732286321422788646310795399335459486620048635774383328482244296344639685930723878721031420903702568940358483449190454825194566138211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanH0) + ((q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G024082F03AtanUp - q11EdgeS001G024082F03AtanDown)) = N3.frac (361755042259540211168523732286321422788646310795399335459486620048635774383328482244296344639685930723878721031420903702568940358483449190454825194566138211) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G024082F03AtanSeries.lo = N3.frac (361755042242374785942680632082027630900850398927097457869529513161595162026732060194118338803419831244718635388111019252236349008835251775253870223915533981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_27ce87f2be12afcf
  have hBridge52 : q11EdgeS001G024082F03AtanSeries.hi = N3.frac (361755042259540211168523732286321422788646310795399335459486620048635774383328482244296344639685930723878721031420903702568940358483449190454825194566138211) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_21023bf3eae1c14d
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (361755042242374785942680632082027630900850398927097457869529513161595162026732060194118338803419831244718635388111019252236349008835251775253870223915533981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (361755042242374785942680632082027630900850398927097457869529513161595162026732060194118338803419831244718635388111019252236349008835251775253870223915533981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanH0) - ((q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanP6) / (13 : Rat))) = q11EdgeS001G024082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (361755042259540211168523732286321422788646310795399335459486620048635774383328482244296344639685930723878721031420903702568940358483449190454825194566138211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (361755042259540211168523732286321422788646310795399335459486620048635774383328482244296344639685930723878721031420903702568940358483449190454825194566138211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanH0) + ((q11EdgeS001G024082F03AtanDown * q11EdgeS001G024082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G024082F03AtanUp - q11EdgeS001G024082F03AtanDown)) = q11EdgeS001G024082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f3ea4569c29f5e04 : q11EdgeS001G024082F03AtanShifted.lo = N3.frac (361755042242374785942680632082027630900850398927097457869529513161595162026732060194118338803419831244718635388111019252236349008835251775253870223915533981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b77b3ab6e4df0e35 : q11EdgeS001G024082F03AtanShifted.hi = N3.frac (361755042259540211168523732286321422788646310795399335459486620048635774383328482244296344639685930723878721031420903702568940358483449190454825194566138211) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F03AtanShifted_exact : atanS q11EdgeS001G024082F03AtanReduced = q11EdgeS001G024082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G024082F03AtanReduced q11EdgeS001G024082F03AtanRatio q11EdgeS001G024082F03AtanIndex q11EdgeS001G024082F03AtanSeries q11EdgeS001G024082F03AtanShifted
    q11EdgeS001G024082F03AtanIndex_exact q11EdgeS001G024082F03AtanRatio_exact q11EdgeS001G024082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F03AtanSeries.lo = N3.frac (361755042242374785942680632082027630900850398927097457869529513161595162026732060194118338803419831244718635388111019252236349008835251775253870223915533981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_27ce87f2be12afcf
  have hBridge5 : q11EdgeS001G024082F03AtanSeries.hi = N3.frac (361755042259540211168523732286321422788646310795399335459486620048635774383328482244296344639685930723878721031420903702568940358483449190454825194566138211) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_21023bf3eae1c14d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (361755042242374785942680632082027630900850398927097457869529513161595162026732060194118338803419831244718635388111019252236349008835251775253870223915533981 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (361755042242374785942680632082027630900850398927097457869529513161595162026732060194118338803419831244718635388111019252236349008835251775253870223915533981 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G024082F03AtanSeries.lo) = N3.frac (361755042242374785942680632082027630900850398927097457869529513161595162026732060194118338803419831244718635388111019252236349008835251775253870223915533981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (361755042259540211168523732286321422788646310795399335459486620048635774383328482244296344639685930723878721031420903702568940358483449190454825194566138211 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (361755042259540211168523732286321422788646310795399335459486620048635774383328482244296344639685930723878721031420903702568940358483449190454825194566138211 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G024082F03AtanSeries.hi) = N3.frac (361755042259540211168523732286321422788646310795399335459486620048635774383328482244296344639685930723878721031420903702568940358483449190454825194566138211) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G024082F03AtanShifted.lo = N3.frac (361755042242374785942680632082027630900850398927097457869529513161595162026732060194118338803419831244718635388111019252236349008835251775253870223915533981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3ea4569c29f5e04
  have hBridge17 : q11EdgeS001G024082F03AtanShifted.hi = N3.frac (361755042259540211168523732286321422788646310795399335459486620048635774383328482244296344639685930723878721031420903702568940358483449190454825194566138211) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b77b3ab6e4df0e35
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (361755042242374785942680632082027630900850398927097457869529513161595162026732060194118338803419831244718635388111019252236349008835251775253870223915533981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (361755042242374785942680632082027630900850398927097457869529513161595162026732060194118338803419831244718635388111019252236349008835251775253870223915533981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G024082F03AtanSeries.lo) = q11EdgeS001G024082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (361755042259540211168523732286321422788646310795399335459486620048635774383328482244296344639685930723878721031420903702568940358483449190454825194566138211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (361755042259540211168523732286321422788646310795399335459486620048635774383328482244296344639685930723878721031420903702568940358483449190454825194566138211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G024082F03AtanSeries.hi) = q11EdgeS001G024082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G024082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_227f03ffd7090f4f : q11EdgeS001G024082F03AtanPositive.lo = N3.frac (558563277629278104003846666553142330209370187588452656910645957147451671275579254781622300499270818313199379277149792807436455830192063006031761225472659879544462151663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_41d908a6db9d05b1 : q11EdgeS001G024082F03AtanPositive.hi = N3.frac (558563277629605508509008162207462285780163952751878204854321575073172018080382193857907621311993161401101045965705603930635996414546936685961713416180069262350397009149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F03AtanPositive_exact : atanP q11EdgeS001G024082F03AtanMagnitude = q11EdgeS001G024082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G024082F03AtanMagnitude q11EdgeS001G024082F03AtanReduced q11EdgeS001G024082F03AtanShifted q11EdgeS001G024082F03AtanPositive
    q11EdgeS001G024082F03AtanReduced_exact q11EdgeS001G024082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F03AtanMagnitude = N3.frac (7393264485001834578429) (141726033275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt7 : (1 : Int) * 141726033275000000000 < (7393264485001834578429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7251538451726834578428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G024082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G024082F03AtanShifted.lo = N3.frac (361755042242374785942680632082027630900850398927097457869529513161595162026732060194118338803419831244718635388111019252236349008835251775253870223915533981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3ea4569c29f5e04
  have hBridge24 : q11EdgeS001G024082F03AtanShifted.hi = N3.frac (361755042259540211168523732286321422788646310795399335459486620048635774383328482244296344639685930723878721031420903702568940358483449190454825194566138211) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b77b3ab6e4df0e35
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (361755042259540211168523732286321422788646310795399335459486620048635774383328482244296344639685930723878721031420903702568940358483449190454825194566138211 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (558563277629278104003846666553142330209370187588452656910645957147451671275579254781622300499270818313199379277149792807436455830192063006031761225472659879544462151663721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082F03AtanShifted.hi) = N3.frac (558563277629278104003846666553142330209370187588452656910645957147451671275579254781622300499270818313199379277149792807436455830192063006031761225472659879544462151663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (361755042242374785942680632082027630900850398927097457869529513161595162026732060194118338803419831244718635388111019252236349008835251775253870223915533981 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (558563277629605508509008162207462285780163952751878204854321575073172018080382193857907621311993161401101045965705603930635996414546936685961713416180069262350397009149847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082F03AtanShifted.lo) = N3.frac (558563277629605508509008162207462285780163952751878204854321575073172018080382193857907621311993161401101045965705603930635996414546936685961713416180069262350397009149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G024082F03AtanPositive.lo = N3.frac (558563277629278104003846666553142330209370187588452656910645957147451671275579254781622300499270818313199379277149792807436455830192063006031761225472659879544462151663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_227f03ffd7090f4f
  have hBridge46 : q11EdgeS001G024082F03AtanPositive.hi = N3.frac (558563277629605508509008162207462285780163952751878204854321575073172018080382193857907621311993161401101045965705603930635996414546936685961713416180069262350397009149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_41d908a6db9d05b1
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (558563277629278104003846666553142330209370187588452656910645957147451671275579254781622300499270818313199379277149792807436455830192063006031761225472659879544462151663721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (558563277629278104003846666553142330209370187588452656910645957147451671275579254781622300499270818313199379277149792807436455830192063006031761225472659879544462151663721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082F03AtanShifted.hi) = q11EdgeS001G024082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (558563277629605508509008162207462285780163952751878204854321575073172018080382193857907621311993161401101045965705603930635996414546936685961713416180069262350397009149847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (558563277629605508509008162207462285780163952751878204854321575073172018080382193857907621311993161401101045965705603930635996414546936685961713416180069262350397009149847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082F03AtanShifted.lo) = q11EdgeS001G024082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G024082F03AtanValue_exact : atanI q11EdgeS001G024082F03AtanArgument = q11EdgeS001G024082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G024082F03AtanArgument q11EdgeS001G024082F03AtanMagnitude q11EdgeS001G024082F03AtanPositive q11EdgeS001G024082F03AtanValue
    q11EdgeS001G024082F03AtanMagnitude_exact q11EdgeS001G024082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F03AtanArgument = N3.frac (7393264485001834578429) (141726033275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt7 : (0 : Int) * 141726033275000000000 ≤ (7393264485001834578429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7393264485001834578429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G024082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082F03AtanPositive.lo = N3.frac (558563277629278104003846666553142330209370187588452656910645957147451671275579254781622300499270818313199379277149792807436455830192063006031761225472659879544462151663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_227f03ffd7090f4f
  have hBridge10 : q11EdgeS001G024082F03AtanPositive.hi = N3.frac (558563277629605508509008162207462285780163952751878204854321575073172018080382193857907621311993161401101045965705603930635996414546936685961713416180069262350397009149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_41d908a6db9d05b1
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1706034192867 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (558563277629278104003846666553142330209370187588452656910645957147451671275579254781622300499270818313199379277149792807436455830192063006031761225472659879544462151663721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 286315993646667099855250472890199170322143813098618769007637710886651086741197672437412769633575017145376990314538315025772091225433482430009507790941265742201263275114496 rfl
  have hInt13 : (558563277629278104003846666553142330209370187588452656910645957147451671275579254781622300499270818313199379277149792807436455830192063006031761225472659879544462151663721 : Int) * 1099511627776 < ((1706034192867 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 73669064782731607504964687982845760858516931442420912247916145743940580395151363999884352702412172207312684213112913974741071179618782047742405112533934257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G024082F03AtanPositive.lo) = N3.frac (1706034192867) 1099511627776 := root129_rdn_cert (1706034192867 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1706034192869 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (558563277629605508509008162207462285780163952751878204854321575073172018080382193857907621311993161401101045965705603930635996414546936685961713416180069262350397009149847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 286315995628580273135119867980606178371389948293087317783507026968179498280279562210830345801091620750082834480020831184660327479022172814818466320435007210190240871350271 rfl
  have hInt17 : (558563277629605508509008162207462285780163952751878204854321575073172018080382193857907621311993161401101045965705603930635996414546936685961713416180069262350397009149847 : Int) * 1099511627776 ≤ (1706034192869 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 73669062800818434225095292892438752809270796247952363472046829662412168856069474226466776534895568602606840047630397815852834926030091662933446583040192789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G024082F03AtanPositive.hi) = N3.frac (1706034192869) 1099511627776 := root129_rup_cert (1706034192869 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G024082F03AtanValue.lo = N3.frac (1706034192867) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G024082F03AtanValue.hi = N3.frac (1706034192869) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1706034192867 : Int) * 1099511627776 = (1706034192867 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G024082F03AtanPositive.lo) = q11EdgeS001G024082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1706034192869 : Int) * 1099511627776 = (1706034192869 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G024082F03AtanPositive.hi) = q11EdgeS001G024082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G024082F03 : EV := ⟨⟨((2610823627015 : Rat) / 549755813888), ((5221647254037 : Rat) / 1099511627776)⟩, ⟨((975905171621 : Rat) / 549755813888), ((1951810343243 : Rat) / 1099511627776)⟩, ⟨((1706034192867 : Rat) / 1099511627776), ((1706034192869 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G024082F03AtU_exact : edge q11EdgeS001G024082F03U q11EdgeS001G024082Y = q11EdgeS001G024082F03 := by
  refine q11Edge082_exact q11EdgeS001G024082F03U q11EdgeS001G024082Y q11EdgeS001G024082F03LogArgument q11EdgeS001G024082F03AtanArgument q11EdgeS001G024082F03LogValue q11EdgeS001G024082F03AtanValue q11EdgeS001G024082F03
    q11EdgeS001G024082F03LogArgument_exact q11EdgeS001G024082F03AtanArgument_exact q11EdgeS001G024082F03LogValue_exact q11EdgeS001G024082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F03U = N3.frac (7393264485001834578429) (1253064208311491605000) := rfl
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
  have hInt18 : (0 : Int) * 1253064208311491605000 ≤ (7393264485001834578429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7393264485001834578429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G024082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250612841662298321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250612841662298320 rfl
  have hInt22 : (0 : Int) * 250612841662298321 ≤ (28345206655000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28345206655000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G024082F03LogValue.lo = N3.frac (975905171621) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G024082F03LogValue.hi = N3.frac (1951810343243) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (975905171621 : Int) * (549755813888 : Int) = (975905171621 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F03LogValue.lo) = N3.frac (975905171621) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1951810343243 : Int) * (1099511627776 : Int) = (1951810343243 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F03LogValue.hi) = N3.frac (1951810343243) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G024082F03AtanValue.lo = N3.frac (1706034192867) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G024082F03AtanValue.hi = N3.frac (1706034192869) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((975905171621 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (426149357733 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F03LogValue.lo) - (1 : Rat)) = N3.frac (426149357733) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688879333694206441530054410240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7393264485001834578429 : Int) * (426149357733 : Int) * (688879333694206441530054410240000 : Int) = (3150634911833730816924229166141457 : Int) * 1253064208311491605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F03LogValue.lo) - (1 : Rat))) = N3.frac (3150634911833730816924229166141457) (688879333694206441530054410240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4305495835588790259562840064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28345206655000000 : Int) * (1706034192867 : Int) * (4305495835588790259562840064 : Int) = (755592058707988155154453125 : Int) * 250612841662298321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G024082Y * q11EdgeS001G024082F03AtanValue.lo) = N3.frac (755592058707988155154453125) (4305495835588790259562840064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688879333694206441530054410240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4305495835588790259562840064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688879333694206441530054410240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3150634911833730816924229166141457 : Int) * 4305495835588790259562840064 + (755592058707988155154453125 : Int) * 688879333694206441530054410240000) * (688879333694206441530054410240000 : Int) = (3271529641227008921748941666141457 : Int) * 688879333694206441530054410240000 * 4305495835588790259562840064 := rfl
  have hBridge57 : ((q11EdgeS001G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F03AtanValue.lo)) = N3.frac (3271529641227008921748941666141457) (688879333694206441530054410240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1951810343243 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (852298715467 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F03LogValue.hi) - (1 : Rat)) = N3.frac (852298715467) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1377758667388412883060108820480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7393264485001834578429 : Int) * (852298715467 : Int) * (1377758667388412883060108820480000 : Int) = (6301269823674854898333460166861343 : Int) * 1253064208311491605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F03LogValue.hi) - (1 : Rat))) = N3.frac (6301269823674854898333460166861343) (1377758667388412883060108820480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4305495835588790259562840064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28345206655000000 : Int) * (1706034192869 : Int) * (4305495835588790259562840064 : Int) = (755592058708873942862421875 : Int) * 250612841662298321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G024082Y * q11EdgeS001G024082F03AtanValue.hi) = N3.frac (755592058708873942862421875) (4305495835588790259562840064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1377758667388412883060108820480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4305495835588790259562840064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1377758667388412883060108820480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((6301269823674854898333460166861343 : Int) * 4305495835588790259562840064 + (755592058708873942862421875 : Int) * 1377758667388412883060108820480000) * (1377758667388412883060108820480000 : Int) = (6543059282461694560049435166861343 : Int) * 1377758667388412883060108820480000 * 4305495835588790259562840064 := rfl
  have hBridge77 : ((q11EdgeS001G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F03AtanValue.hi)) = N3.frac (6543059282461694560049435166861343) (1377758667388412883060108820480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688879333694206441530054410240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5221647254030 : Int) * 688879333694206441530054410240000 ≤ (3271529641227008921748941666141457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 572736352507097198275817879109632 rfl
  have hInt80 : (3271529641227008921748941666141457 : Int) * 1099511627776 < ((5221647254030 : Int)+1) * 688879333694206441530054410240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116142981187109243254236531130367 rfl
  have hBridge81 : (rdn ((q11EdgeS001G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F03AtanValue.lo))) = N3.frac (5221647254030) 1099511627776 := root129_rdn_cert (5221647254030 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1377758667388412883060108820480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5221647254037 : Int)-1) * 1377758667388412883060108820480000 < (6543059282461694560049435166861343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1319559812255436154358535362183167 rfl
  have hInt84 : (6543059282461694560049435166861343 : Int) * 1099511627776 ≤ (5221647254037 : Int) * 1377758667388412883060108820480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58198855132976728701573458296832 rfl
  have hBridge85 : (rup ((q11EdgeS001G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F03AtanValue.hi))) = N3.frac (5221647254037) 1099511627776 := root129_rup_cert (5221647254037 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G024082F03.g.lo = N3.frac (2610823627015) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5221647254030 : Int) * 549755813888 = (2610823627015 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F03AtanValue.lo))) = q11EdgeS001G024082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G024082F03.g.hi = N3.frac (5221647254037) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5221647254037 : Int) * 1099511627776 = (5221647254037 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F03AtanValue.hi))) = q11EdgeS001G024082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G024082F03.l.lo = N3.frac (975905171621) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (975905171621 : Int) * 549755813888 = (975905171621 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F03LogValue.lo) = q11EdgeS001G024082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G024082F03.l.hi = N3.frac (1951810343243) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1951810343243 : Int) * 1099511627776 = (1951810343243 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F03LogValue.hi) = q11EdgeS001G024082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G024082F03.a.lo = N3.frac (1706034192867) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1706034192867 : Int) * 1099511627776 = (1706034192867 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G024082F03AtanValue.lo = q11EdgeS001G024082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G024082F03.a.hi = N3.frac (1706034192869) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1706034192869 : Int) * 1099511627776 = (1706034192869 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G024082F03AtanValue.hi = q11EdgeS001G024082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G024082F03_exact : edge (q11EdgeS001G024082X + frequencyEdge 3) q11EdgeS001G024082Y = q11EdgeS001G024082F03 := by
  rw [q11EdgeS001G024082F03U_exact]
  exact q11EdgeS001G024082F03AtU_exact

end Li2Lean.P0.Q11Data
end
