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
def q11EdgeS001G024082F01U : Rat := ((4887136068378851368429 : Rat) / 1253064208311491605000)
def q11EdgeS001G024082F01LogArgument : Rat := ((23904185219357363405490198153704525897928041 : Rat) / 1570169910151305226732974699985476025000000)
def q11EdgeS001G024082F01AtanArgument : Rat := ((4887136068378851368429 : Rat) / 141726033275000000000)
theorem q11EdgeS001G024082F01U_exact : q11EdgeS001G024082X + frequencyEdge 1 = q11EdgeS001G024082F01U := by
  have hBridge1 : q11EdgeS001G024082X = N3.frac (3007539755911613960929) (1253064208311491605000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007539755911613960929 : Int) * 2 + (3 : Int) * 1253064208311491605000) * (1253064208311491605000 : Int) = (4887136068378851368429 : Int) * 1253064208311491605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G024082X + frequencyEdge 1) = N3.frac (4887136068378851368429) (1253064208311491605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G024082F01U = N3.frac (4887136068378851368429) (1253064208311491605000) := rfl
  have hInt9 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4887136068378851368429 : Int) * 1253064208311491605000 = (4887136068378851368429 : Int) * 1253064208311491605000 := rfl
  have hBridge12 : (q11EdgeS001G024082X + frequencyEdge 1) = q11EdgeS001G024082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G024082F01LogArgument_exact : q11EdgeS001G024082F01U ^ 2 + q11EdgeS001G024082Y ^ 2 = q11EdgeS001G024082F01LogArgument := by
  have hBridge1 : q11EdgeS001G024082F01U = N3.frac (4887136068378851368429) (1253064208311491605000) := rfl
  have hInt2 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4887136068378851368429 : Int) * (4887136068378851368429 : Int) * (1570169910151305226732974699985476025000000 : Int) = (23884098950849496998264573153704525897928041 : Int) * 1253064208311491605000 * 1253064208311491605000 := rfl
  have hBridge6 : (q11EdgeS001G024082F01U * q11EdgeS001G024082F01U) = N3.frac (23884098950849496998264573153704525897928041) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F01U ^ 2) = (q11EdgeS001G024082F01U * q11EdgeS001G024082F01U) := pow_two q11EdgeS001G024082F01U
  have hBridge8 : (q11EdgeS001G024082F01U ^ 2) = N3.frac (23884098950849496998264573153704525897928041) (1570169910151305226732974699985476025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((23884098950849496998264573153704525897928041 : Int) * 62806796406052209069318987999419041 + (803450740314656289025000000000000 : Int) * 1570169910151305226732974699985476025000000) * (1570169910151305226732974699985476025000000 : Int) = (23904185219357363405490198153704525897928041 : Int) * 1570169910151305226732974699985476025000000 * 62806796406052209069318987999419041 := rfl
  have hBridge21 : ((q11EdgeS001G024082F01U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = N3.frac (23904185219357363405490198153704525897928041) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G024082F01LogArgument = N3.frac (23904185219357363405490198153704525897928041) (1570169910151305226732974699985476025000000) := rfl
  have hInt23 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23904185219357363405490198153704525897928041 : Int) * 1570169910151305226732974699985476025000000 = (23904185219357363405490198153704525897928041 : Int) * 1570169910151305226732974699985476025000000 := rfl
  have hBridge26 : ((q11EdgeS001G024082F01U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = q11EdgeS001G024082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G024082F01AtanArgument_exact : q11EdgeS001G024082F01U / q11EdgeS001G024082Y = q11EdgeS001G024082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G024082F01U = N3.frac (4887136068378851368429) (1253064208311491605000) := rfl
  have hBridge2 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28345206655000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4887136068378851368429 : Int) * 250612841662298321 * (141726033275000000000 : Int) = (4887136068378851368429 : Int) * 1253064208311491605000 * (28345206655000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G024082F01U / q11EdgeS001G024082Y) = N3.frac (4887136068378851368429) (141726033275000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G024082F01AtanArgument = N3.frac (4887136068378851368429) (141726033275000000000) := rfl
  have hInt10 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4887136068378851368429 : Int) * 141726033275000000000 = (4887136068378851368429 : Int) * 141726033275000000000 := rfl
  have hBridge13 : (q11EdgeS001G024082F01U / q11EdgeS001G024082Y) = q11EdgeS001G024082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G024082F01LogK : Int := 4
def q11EdgeS001G024082F01LogDown : Rat := ((1046181747245 : Rat) / 1099511627776)
def q11EdgeS001G024082F01LogUp : Rat := ((523090873623 : Rat) / 549755813888)
def q11EdgeS001G024082F01LogY : Rat := ((-53329880531 : Rat) / 2145693375021)
theorem q11EdgeS001G024082F01LogK_exact : logRed q11EdgeS001G024082F01LogArgument = q11EdgeS001G024082F01LogK := by
  have hBridge1 : q11EdgeS001G024082F01LogArgument = N3.frac (23904185219357363405490198153704525897928041) (1570169910151305226732974699985476025000000) := rfl
  have hInt2 : (1570169910151305226732974699985476025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (239608778864662842494494223099905660009561 : Int) * 23904185219357363405490198153704525897928041 + (-3647791613592321733516475137363018620033046 : Int) * 1570169910151305226732974699985476025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G024082F01LogArgument.num = (23904185219357363405490198153704525897928041 : Int) ∧ q11EdgeS001G024082F01LogArgument.den = (1570169910151305226732974699985476025000000 : Nat) := N3.canonical hInt2 (239608778864662842494494223099905660009561) (-3647791613592321733516475137363018620033046) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23904185219357363405490198153704525897928041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23904185219357363405490198153704525897928041 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23904185219357363405490198153704525897928041 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1570169910151305226732974699985476025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1570169910151305226732974699985476025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1570169910151305226732974699985476025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25122718562420883627727595199767616400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23904185219357363405490198153704525897928041 : Int) * 1 * (25122718562420883627727595199767616400000000 : Int) = (23904185219357363405490198153704525897928041 : Int) * 1570169910151305226732974699985476025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G024082F01LogArgument / pow2z (4 : Int)) = N3.frac (23904185219357363405490198153704525897928041) (25122718562420883627727595199767616400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25122718562420883627727595199767616400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25122718562420883627727595199767616399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23904185219357363405490198153704525897928041 : Int) * 3 ≤ (4 : Int) * 25122718562420883627727595199767616400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28778318591611444294439786337956887906215877 rfl
  have hBridge42 : (q11EdgeS001G024082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25122718562420883627727595199767616400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25122718562420883627727595199767616399999999 rfl
  have hInt45 : (2 : Int) * 25122718562420883627727595199767616400000000 ≤ (23904185219357363405490198153704525897928041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21467118533230322961015404061578344893784123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G024082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G024082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G024082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23904185219357363405490198153704525897928041 : Int) - (Nat.log2 1570169910151305226732974699985476025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G024082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G024082F01LogDown_exact : rdn (q11EdgeS001G024082F01LogArgument / pow2z q11EdgeS001G024082F01LogK) = q11EdgeS001G024082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G024082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G024082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F01LogArgument = N3.frac (23904185219357363405490198153704525897928041) (1570169910151305226732974699985476025000000) := rfl
  have hInt10 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25122718562420883627727595199767616400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23904185219357363405490198153704525897928041 : Int) * 1 * (25122718562420883627727595199767616400000000 : Int) = (23904185219357363405490198153704525897928041 : Int) * 1570169910151305226732974699985476025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F01LogArgument / pow2z q11EdgeS001G024082F01LogK) = N3.frac (23904185219357363405490198153704525897928041) (25122718562420883627727595199767616400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25122718562420883627727595199767616400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1046181747245 : Int) * 25122718562420883627727595199767616400000000 ≤ (23904185219357363405490198153704525897928041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16739631889232832197493371248291567624866816 rfl
  have hInt18 : (23904185219357363405490198153704525897928041 : Int) * 1099511627776 < ((1046181747245 : Int)+1) * 25122718562420883627727595199767616400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8383086673188051430234223951476048775133183 rfl
  have hBridge19 : (rdn (q11EdgeS001G024082F01LogArgument / pow2z q11EdgeS001G024082F01LogK)) = N3.frac (1046181747245) 1099511627776 := root129_rdn_cert (1046181747245 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082F01LogDown = N3.frac (1046181747245) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046181747245 : Int) * 1099511627776 = (1046181747245 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G024082F01LogArgument / pow2z q11EdgeS001G024082F01LogK)) = q11EdgeS001G024082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082F01LogUp_exact : rup (q11EdgeS001G024082F01LogArgument / pow2z q11EdgeS001G024082F01LogK) = q11EdgeS001G024082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G024082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G024082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F01LogArgument = N3.frac (23904185219357363405490198153704525897928041) (1570169910151305226732974699985476025000000) := rfl
  have hInt10 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25122718562420883627727595199767616400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23904185219357363405490198153704525897928041 : Int) * 1 * (25122718562420883627727595199767616400000000 : Int) = (23904185219357363405490198153704525897928041 : Int) * 1570169910151305226732974699985476025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F01LogArgument / pow2z q11EdgeS001G024082F01LogK) = N3.frac (23904185219357363405490198153704525897928041) (25122718562420883627727595199767616400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25122718562420883627727595199767616400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1046181747246 : Int)-1) * 25122718562420883627727595199767616400000000 < (23904185219357363405490198153704525897928041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16739631889232832197493371248291567624866815 rfl
  have hInt18 : (23904185219357363405490198153704525897928041 : Int) * 1099511627776 ≤ (1046181747246 : Int) * 25122718562420883627727595199767616400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8383086673188051430234223951476048775133184 rfl
  have hBridge19 : (rup (q11EdgeS001G024082F01LogArgument / pow2z q11EdgeS001G024082F01LogK)) = N3.frac (1046181747246) 1099511627776 := root129_rup_cert (1046181747246 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082F01LogUp = N3.frac (523090873623) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046181747246 : Int) * 549755813888 = (523090873623 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G024082F01LogArgument / pow2z q11EdgeS001G024082F01LogK)) = q11EdgeS001G024082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082F01LogY_exact : logCoordinate q11EdgeS001G024082F01LogDown = q11EdgeS001G024082F01LogY := by
  have hBridge1 : q11EdgeS001G024082F01LogDown = N3.frac (1046181747245) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1046181747245 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-53329880531 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G024082F01LogDown - (1 : Rat)) = N3.frac (-53329880531) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1046181747245 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2145693375021 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G024082F01LogDown + (1 : Rat)) = N3.frac (2145693375021) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-53329880531 : Int) * 1099511627776 * (2145693375021 : Int) = (-53329880531 : Int) * 1099511627776 * (2145693375021 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G024082F01LogDown - (1 : Rat)) / (q11EdgeS001G024082F01LogDown + (1 : Rat))) = N3.frac (-53329880531) (2145693375021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G024082F01LogDown = ((q11EdgeS001G024082F01LogDown - (1 : Rat)) / (q11EdgeS001G024082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G024082F01LogDown = N3.frac (-53329880531) (2145693375021) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G024082F01LogY = N3.frac (-53329880531) (2145693375021) := rfl
  have hInt23 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-53329880531 : Int) * 2145693375021 = (-53329880531 : Int) * 2145693375021 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G024082F01LogDown = q11EdgeS001G024082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G024082F01LogH0 : Rat := ((37932152568641474581308296967313948112873747687042708140898726501945803504294759633516693071422797964212662989439179092069052 : Rat) / 37924340542392803722490570323639997516905983466029347386651100927019100337129117088181147250640372814017917935352631936683685)
def q11EdgeS001G024082F01LogH1 : Rat := ((2746771118700672284837938810976883597276747989306785861213256849217368895690282387381378281815861247 : Rat) / 8237258916459156534485171987412525963912021505063807516910710028092731903555937687480058157914088285)
def q11EdgeS001G024082F01LogH2 : Rat := ((357988496529120722763015310120910977317499793252813689096172776341597758432 : Rat) / 1789152652000334201340758183995300240816365838333903595861232794111843628885)
def q11EdgeS001G024082F01LogH3 : Rat := ((11108431723254154748846477724308482276047179399371 : Rat) / 77721660679225806104811046959359939034583490213097)
def q11EdgeS001G024082F01LogH4 : Rat := ((1876651753374672733697500 : Rat) / 16881333551899702404751617)
def q11EdgeS001G024082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082F01LogP1 : Rat := ((2844076157450732841961 : Rat) / 4604000059609009746750441)
def q11EdgeS001G024082F01LogP2 : Rat := ((8088769189379725707199418542576239802325521 : Rat) / 21196816548879765301312103716189074282159133694481)
def q11EdgeS001G024082F01LogP3 : Rat := ((23005075594636969427741527508005417454370516673318023937169986681 : Rat) / 97590144654563683709495900945198194953619954818212923410612697860646016121)
def q11EdgeS001G024082F01LogP4 : Rat := ((65428186999058744922475975984520044936229361902147366978512993524204919517279647921441 : Rat) / 449305031806863083699191199313410507122473900276207682740584183350512649284869328408003172249859361)
def q11EdgeS001G024082F01LogP5 : Rat := ((186082746669250990546800236833775436171948418465899580825406399703744981174129468571685689137453588396385801 : Rat) / 2068600393221425657590394744925818046376690007237964402908241868746496382025224568446244395489474880764613705564689014728201)
def q11EdgeS001G024082F01LogP6 : Rat := ((529233503114961512508927252081267506431949323891778184703666931064507013257021570615217931753420168573609964262087261665717395761 : Rat) / 9523836333698664729213934312648245403696346189591258560199145823588994885162153488845849206607760149239636198735391549735236790210141738948591886641)
theorem q11EdgeS001G024082F01LogH6_exact : hsum (q11EdgeS001G024082F01LogY ^ 2) 6 0 = q11EdgeS001G024082F01LogH6 := by
  have hBridge1 : q11EdgeS001G024082F01LogY = N3.frac (-53329880531) (2145693375021) := rfl
  have hInt2 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53329880531 : Int) * (-53329880531 : Int) * (4604000059609009746750441 : Int) = (2844076157450732841961 : Int) * 2145693375021 * 2145693375021 := rfl
  have hBridge6 : (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) = N3.frac (2844076157450732841961) (4604000059609009746750441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F01LogY ^ 2) = (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) := pow_two q11EdgeS001G024082F01LogY
  have hBridge8 : (q11EdgeS001G024082F01LogY ^ 2) = N3.frac (2844076157450732841961) (4604000059609009746750441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G024082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G024082F01LogH5_exact : hsum (q11EdgeS001G024082F01LogY ^ 2) 5 1 = q11EdgeS001G024082F01LogH5 := by
  have hBridge1 : q11EdgeS001G024082F01LogY = N3.frac (-53329880531) (2145693375021) := rfl
  have hInt2 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53329880531 : Int) * (-53329880531 : Int) * (4604000059609009746750441 : Int) = (2844076157450732841961 : Int) * 2145693375021 * 2145693375021 := rfl
  have hBridge6 : (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) = N3.frac (2844076157450732841961) (4604000059609009746750441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F01LogY ^ 2) = (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) := pow_two q11EdgeS001G024082F01LogY
  have hBridge8 : (q11EdgeS001G024082F01LogY ^ 2) = N3.frac (2844076157450732841961) (4604000059609009746750441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2844076157450732841961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4604000059609009746750441 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G024082F01LogY ^ 2) * q11EdgeS001G024082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082F01LogY ^ 2) * q11EdgeS001G024082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082F01LogY ^ 2) * q11EdgeS001G024082F01LogH6)) = q11EdgeS001G024082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F01LogY ^ 2) 5 0 q11EdgeS001G024082F01LogH6 q11EdgeS001G024082F01LogH5 q11EdgeS001G024082F01LogH6_exact hBridge32
theorem q11EdgeS001G024082F01LogH4_exact : hsum (q11EdgeS001G024082F01LogY ^ 2) 4 2 = q11EdgeS001G024082F01LogH4 := by
  have hBridge1 : q11EdgeS001G024082F01LogY = N3.frac (-53329880531) (2145693375021) := rfl
  have hInt2 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53329880531 : Int) * (-53329880531 : Int) * (4604000059609009746750441 : Int) = (2844076157450732841961 : Int) * 2145693375021 * 2145693375021 := rfl
  have hBridge6 : (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) = N3.frac (2844076157450732841961) (4604000059609009746750441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F01LogY ^ 2) = (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) := pow_two q11EdgeS001G024082F01LogY
  have hBridge8 : (q11EdgeS001G024082F01LogY ^ 2) = N3.frac (2844076157450732841961) (4604000059609009746750441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F01LogH4 = N3.frac (1876651753374672733697500) (16881333551899702404751617) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50644000655699107214254851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2844076157450732841961 : Int) * (1 : Int) * (50644000655699107214254851 : Int) = (2844076157450732841961 : Int) * 4604000059609009746750441 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G024082F01LogY ^ 2) * q11EdgeS001G024082F01LogH5) = N3.frac (2844076157450732841961) (50644000655699107214254851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50644000655699107214254851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16881333551899702404751617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50644000655699107214254851 + (2844076157450732841961 : Int) * 9) * (16881333551899702404751617 : Int) = (1876651753374672733697500 : Int) * 9 * 50644000655699107214254851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082F01LogY ^ 2) * q11EdgeS001G024082F01LogH5)) = N3.frac (1876651753374672733697500) (16881333551899702404751617) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16881333551899702404751617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16881333551899702404751617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1876651753374672733697500 : Int) * 16881333551899702404751617 = (1876651753374672733697500 : Int) * 16881333551899702404751617 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082F01LogY ^ 2) * q11EdgeS001G024082F01LogH5)) = q11EdgeS001G024082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F01LogY ^ 2) 4 1 q11EdgeS001G024082F01LogH5 q11EdgeS001G024082F01LogH4 q11EdgeS001G024082F01LogH5_exact hBridge32
theorem q11EdgeS001G024082F01LogH3_exact : hsum (q11EdgeS001G024082F01LogY ^ 2) 3 3 = q11EdgeS001G024082F01LogH3 := by
  have hBridge1 : q11EdgeS001G024082F01LogY = N3.frac (-53329880531) (2145693375021) := rfl
  have hInt2 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53329880531 : Int) * (-53329880531 : Int) * (4604000059609009746750441 : Int) = (2844076157450732841961 : Int) * 2145693375021 * 2145693375021 := rfl
  have hBridge6 : (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) = N3.frac (2844076157450732841961) (4604000059609009746750441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F01LogY ^ 2) = (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) := pow_two q11EdgeS001G024082F01LogY
  have hBridge8 : (q11EdgeS001G024082F01LogY ^ 2) = N3.frac (2844076157450732841961) (4604000059609009746750441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F01LogH3 = N3.frac (11108431723254154748846477724308482276047179399371) (77721660679225806104811046959359939034583490213097) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F01LogH4 = N3.frac (1876651753374672733697500) (16881333551899702404751617) := rfl
  have hInt19 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16881333551899702404751617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77721660679225806104811046959359939034583490213097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2844076157450732841961 : Int) * (1876651753374672733697500 : Int) * (77721660679225806104811046959359939034583490213097 : Int) = (5337340507611019587756730114205271106680797500 : Int) * 4604000059609009746750441 * 16881333551899702404751617 := rfl
  have hBridge23 : ((q11EdgeS001G024082F01LogY ^ 2) * q11EdgeS001G024082F01LogH4) = N3.frac (5337340507611019587756730114205271106680797500) (77721660679225806104811046959359939034583490213097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77721660679225806104811046959359939034583490213097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77721660679225806104811046959359939034583490213097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77721660679225806104811046959359939034583490213097 + (5337340507611019587756730114205271106680797500 : Int) * 7) * (77721660679225806104811046959359939034583490213097 : Int) = (11108431723254154748846477724308482276047179399371 : Int) * 7 * 77721660679225806104811046959359939034583490213097 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082F01LogY ^ 2) * q11EdgeS001G024082F01LogH4)) = N3.frac (11108431723254154748846477724308482276047179399371) (77721660679225806104811046959359939034583490213097) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77721660679225806104811046959359939034583490213097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77721660679225806104811046959359939034583490213097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11108431723254154748846477724308482276047179399371 : Int) * 77721660679225806104811046959359939034583490213097 = (11108431723254154748846477724308482276047179399371 : Int) * 77721660679225806104811046959359939034583490213097 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082F01LogY ^ 2) * q11EdgeS001G024082F01LogH4)) = q11EdgeS001G024082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F01LogY ^ 2) 3 2 q11EdgeS001G024082F01LogH4 q11EdgeS001G024082F01LogH3 q11EdgeS001G024082F01LogH4_exact hBridge32
theorem q11EdgeS001G024082F01LogH2_exact : hsum (q11EdgeS001G024082F01LogY ^ 2) 2 4 = q11EdgeS001G024082F01LogH2 := by
  have hBridge1 : q11EdgeS001G024082F01LogY = N3.frac (-53329880531) (2145693375021) := rfl
  have hInt2 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53329880531 : Int) * (-53329880531 : Int) * (4604000059609009746750441 : Int) = (2844076157450732841961 : Int) * 2145693375021 * 2145693375021 := rfl
  have hBridge6 : (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) = N3.frac (2844076157450732841961) (4604000059609009746750441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F01LogY ^ 2) = (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) := pow_two q11EdgeS001G024082F01LogY
  have hBridge8 : (q11EdgeS001G024082F01LogY ^ 2) = N3.frac (2844076157450732841961) (4604000059609009746750441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F01LogH2 = N3.frac (357988496529120722763015310120910977317499793252813689096172776341597758432) (1789152652000334201340758183995300240816365838333903595861232794111843628885) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F01LogH3 = N3.frac (11108431723254154748846477724308482276047179399371) (77721660679225806104811046959359939034583490213097) := rfl
  have hInt19 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77721660679225806104811046959359939034583490213097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (357830530400066840268151636799060048163273167666780719172246558822368725777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2844076157450732841961 : Int) * (11108431723254154748846477724308482276047179399371 : Int) * (357830530400066840268151636799060048163273167666780719172246558822368725777 : Int) = (31593225810776498972734664370185830845325117206593984785243503845806531 : Int) * 4604000059609009746750441 * 77721660679225806104811046959359939034583490213097 := rfl
  have hBridge23 : ((q11EdgeS001G024082F01LogY ^ 2) * q11EdgeS001G024082F01LogH3) = N3.frac (31593225810776498972734664370185830845325117206593984785243503845806531) (357830530400066840268151636799060048163273167666780719172246558822368725777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (357830530400066840268151636799060048163273167666780719172246558822368725777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1789152652000334201340758183995300240816365838333903595861232794111843628885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 357830530400066840268151636799060048163273167666780719172246558822368725777 + (31593225810776498972734664370185830845325117206593984785243503845806531 : Int) * 5) * (1789152652000334201340758183995300240816365838333903595861232794111843628885 : Int) = (357988496529120722763015310120910977317499793252813689096172776341597758432 : Int) * 5 * 357830530400066840268151636799060048163273167666780719172246558822368725777 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082F01LogY ^ 2) * q11EdgeS001G024082F01LogH3)) = N3.frac (357988496529120722763015310120910977317499793252813689096172776341597758432) (1789152652000334201340758183995300240816365838333903595861232794111843628885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1789152652000334201340758183995300240816365838333903595861232794111843628885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1789152652000334201340758183995300240816365838333903595861232794111843628885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (357988496529120722763015310120910977317499793252813689096172776341597758432 : Int) * 1789152652000334201340758183995300240816365838333903595861232794111843628885 = (357988496529120722763015310120910977317499793252813689096172776341597758432 : Int) * 1789152652000334201340758183995300240816365838333903595861232794111843628885 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082F01LogY ^ 2) * q11EdgeS001G024082F01LogH3)) = q11EdgeS001G024082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F01LogY ^ 2) 2 3 q11EdgeS001G024082F01LogH3 q11EdgeS001G024082F01LogH2 q11EdgeS001G024082F01LogH3_exact hBridge32
theorem q11EdgeS001G024082F01LogH1_exact : hsum (q11EdgeS001G024082F01LogY ^ 2) 1 5 = q11EdgeS001G024082F01LogH1 := by
  have hBridge1 : q11EdgeS001G024082F01LogY = N3.frac (-53329880531) (2145693375021) := rfl
  have hInt2 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53329880531 : Int) * (-53329880531 : Int) * (4604000059609009746750441 : Int) = (2844076157450732841961 : Int) * 2145693375021 * 2145693375021 := rfl
  have hBridge6 : (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) = N3.frac (2844076157450732841961) (4604000059609009746750441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F01LogY ^ 2) = (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) := pow_two q11EdgeS001G024082F01LogY
  have hBridge8 : (q11EdgeS001G024082F01LogY ^ 2) = N3.frac (2844076157450732841961) (4604000059609009746750441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F01LogH1 = N3.frac (2746771118700672284837938810976883597276747989306785861213256849217368895690282387381378281815861247) (8237258916459156534485171987412525963912021505063807516910710028092731903555937687480058157914088285) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F01LogH2 = N3.frac (357988496529120722763015310120910977317499793252813689096172776341597758432) (1789152652000334201340758183995300240816365838333903595861232794111843628885) := rfl
  have hInt19 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1789152652000334201340758183995300240816365838333903595861232794111843628885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8237258916459156534485171987412525963912021505063807516910710028092731903555937687480058157914088285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2844076157450732841961 : Int) * (357988496529120722763015310120910977317499793252813689096172776341597758432 : Int) * (8237258916459156534485171987412525963912021505063807516910710028092731903555937687480058157914088285 : Int) = (1018146547620106676214815172708275972740820952183355576353506519791594504969824888025562511165152 : Int) * 4604000059609009746750441 * 1789152652000334201340758183995300240816365838333903595861232794111843628885 := rfl
  have hBridge23 : ((q11EdgeS001G024082F01LogY ^ 2) * q11EdgeS001G024082F01LogH2) = N3.frac (1018146547620106676214815172708275972740820952183355576353506519791594504969824888025562511165152) (8237258916459156534485171987412525963912021505063807516910710028092731903555937687480058157914088285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8237258916459156534485171987412525963912021505063807516910710028092731903555937687480058157914088285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8237258916459156534485171987412525963912021505063807516910710028092731903555937687480058157914088285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8237258916459156534485171987412525963912021505063807516910710028092731903555937687480058157914088285 + (1018146547620106676214815172708275972740820952183355576353506519791594504969824888025562511165152 : Int) * 3) * (8237258916459156534485171987412525963912021505063807516910710028092731903555937687480058157914088285 : Int) = (2746771118700672284837938810976883597276747989306785861213256849217368895690282387381378281815861247 : Int) * 3 * 8237258916459156534485171987412525963912021505063807516910710028092731903555937687480058157914088285 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082F01LogY ^ 2) * q11EdgeS001G024082F01LogH2)) = N3.frac (2746771118700672284837938810976883597276747989306785861213256849217368895690282387381378281815861247) (8237258916459156534485171987412525963912021505063807516910710028092731903555937687480058157914088285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8237258916459156534485171987412525963912021505063807516910710028092731903555937687480058157914088285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8237258916459156534485171987412525963912021505063807516910710028092731903555937687480058157914088285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2746771118700672284837938810976883597276747989306785861213256849217368895690282387381378281815861247 : Int) * 8237258916459156534485171987412525963912021505063807516910710028092731903555937687480058157914088285 = (2746771118700672284837938810976883597276747989306785861213256849217368895690282387381378281815861247 : Int) * 8237258916459156534485171987412525963912021505063807516910710028092731903555937687480058157914088285 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082F01LogY ^ 2) * q11EdgeS001G024082F01LogH2)) = q11EdgeS001G024082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F01LogY ^ 2) 1 4 q11EdgeS001G024082F01LogH2 q11EdgeS001G024082F01LogH1 q11EdgeS001G024082F01LogH2_exact hBridge32
theorem q11EdgeS001G024082F01LogH0_exact : hsum (q11EdgeS001G024082F01LogY ^ 2) 0 6 = q11EdgeS001G024082F01LogH0 := by
  have hBridge1 : q11EdgeS001G024082F01LogY = N3.frac (-53329880531) (2145693375021) := rfl
  have hInt2 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53329880531 : Int) * (-53329880531 : Int) * (4604000059609009746750441 : Int) = (2844076157450732841961 : Int) * 2145693375021 * 2145693375021 := rfl
  have hBridge6 : (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) = N3.frac (2844076157450732841961) (4604000059609009746750441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F01LogY ^ 2) = (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) := pow_two q11EdgeS001G024082F01LogY
  have hBridge8 : (q11EdgeS001G024082F01LogY ^ 2) = N3.frac (2844076157450732841961) (4604000059609009746750441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F01LogH0 = N3.frac (37932152568641474581308296967313948112873747687042708140898726501945803504294759633516693071422797964212662989439179092069052) (37924340542392803722490570323639997516905983466029347386651100927019100337129117088181147250640372814017917935352631936683685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F01LogH1 = N3.frac (2746771118700672284837938810976883597276747989306785861213256849217368895690282387381378281815861247) (8237258916459156534485171987412525963912021505063807516910710028092731903555937687480058157914088285) := rfl
  have hInt19 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8237258916459156534485171987412525963912021505063807516910710028092731903555937687480058157914088285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37924340542392803722490570323639997516905983466029347386651100927019100337129117088181147250640372814017917935352631936683685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2844076157450732841961 : Int) * (2746771118700672284837938810976883597276747989306785861213256849217368895690282387381378281815861247 : Int) * (37924340542392803722490570323639997516905983466029347386651100927019100337129117088181147250640372814017917935352631936683685 : Int) = (7812026248670858817726643673950595967764221013360754247625574926703167165642545335545820782425150194745054086547155385367 : Int) * 4604000059609009746750441 * 8237258916459156534485171987412525963912021505063807516910710028092731903555937687480058157914088285 := rfl
  have hBridge23 : ((q11EdgeS001G024082F01LogY ^ 2) * q11EdgeS001G024082F01LogH1) = N3.frac (7812026248670858817726643673950595967764221013360754247625574926703167165642545335545820782425150194745054086547155385367) (37924340542392803722490570323639997516905983466029347386651100927019100337129117088181147250640372814017917935352631936683685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37924340542392803722490570323639997516905983466029347386651100927019100337129117088181147250640372814017917935352631936683685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37924340542392803722490570323639997516905983466029347386651100927019100337129117088181147250640372814017917935352631936683685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37924340542392803722490570323639997516905983466029347386651100927019100337129117088181147250640372814017917935352631936683685 + (7812026248670858817726643673950595967764221013360754247625574926703167165642545335545820782425150194745054086547155385367 : Int) * 1) * (37924340542392803722490570323639997516905983466029347386651100927019100337129117088181147250640372814017917935352631936683685 : Int) = (37932152568641474581308296967313948112873747687042708140898726501945803504294759633516693071422797964212662989439179092069052 : Int) * 1 * 37924340542392803722490570323639997516905983466029347386651100927019100337129117088181147250640372814017917935352631936683685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082F01LogY ^ 2) * q11EdgeS001G024082F01LogH1)) = N3.frac (37932152568641474581308296967313948112873747687042708140898726501945803504294759633516693071422797964212662989439179092069052) (37924340542392803722490570323639997516905983466029347386651100927019100337129117088181147250640372814017917935352631936683685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37924340542392803722490570323639997516905983466029347386651100927019100337129117088181147250640372814017917935352631936683685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37924340542392803722490570323639997516905983466029347386651100927019100337129117088181147250640372814017917935352631936683685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37932152568641474581308296967313948112873747687042708140898726501945803504294759633516693071422797964212662989439179092069052 : Int) * 37924340542392803722490570323639997516905983466029347386651100927019100337129117088181147250640372814017917935352631936683685 = (37932152568641474581308296967313948112873747687042708140898726501945803504294759633516693071422797964212662989439179092069052 : Int) * 37924340542392803722490570323639997516905983466029347386651100927019100337129117088181147250640372814017917935352631936683685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082F01LogY ^ 2) * q11EdgeS001G024082F01LogH1)) = q11EdgeS001G024082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F01LogY ^ 2) 0 5 q11EdgeS001G024082F01LogH1 q11EdgeS001G024082F01LogH0 q11EdgeS001G024082F01LogH1_exact hBridge32
theorem q11EdgeS001G024082F01LogP0_exact : (q11EdgeS001G024082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G024082F01LogP0 := by
  have hBridge1 : q11EdgeS001G024082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G024082F01LogP1_exact : (q11EdgeS001G024082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G024082F01LogP1 := by
  have hBridge1 : q11EdgeS001G024082F01LogP1 = N3.frac (2844076157450732841961) (4604000059609009746750441) := rfl
  have hBridge2 : q11EdgeS001G024082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082F01LogY = N3.frac (-53329880531) (2145693375021) := rfl
  have hInt4 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53329880531 : Int) * (-53329880531 : Int) * (4604000059609009746750441 : Int) = (2844076157450732841961 : Int) * 2145693375021 * 2145693375021 := rfl
  have hBridge8 : (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) = N3.frac (2844076157450732841961) (4604000059609009746750441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F01LogY ^ 2) = (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) := pow_two q11EdgeS001G024082F01LogY
  have hBridge10 : (q11EdgeS001G024082F01LogY ^ 2) = N3.frac (2844076157450732841961) (4604000059609009746750441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2844076157450732841961 : Int) * (4604000059609009746750441 : Int) = (2844076157450732841961 : Int) * 1 * 4604000059609009746750441 := rfl
  have hBridge15 : (q11EdgeS001G024082F01LogP0 * (q11EdgeS001G024082F01LogY ^ 2)) = N3.frac (2844076157450732841961) (4604000059609009746750441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2844076157450732841961 : Int) * 4604000059609009746750441 = (2844076157450732841961 : Int) * 4604000059609009746750441 := rfl
  have hBridge19 : (q11EdgeS001G024082F01LogP0 * (q11EdgeS001G024082F01LogY ^ 2)) = q11EdgeS001G024082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F01LogY ^ 2) 0 q11EdgeS001G024082F01LogP0 q11EdgeS001G024082F01LogP1 q11EdgeS001G024082F01LogP0_exact hBridge19
theorem q11EdgeS001G024082F01LogP2_exact : (q11EdgeS001G024082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G024082F01LogP2 := by
  have hBridge1 : q11EdgeS001G024082F01LogP2 = N3.frac (8088769189379725707199418542576239802325521) (21196816548879765301312103716189074282159133694481) := rfl
  have hBridge2 : q11EdgeS001G024082F01LogP1 = N3.frac (2844076157450732841961) (4604000059609009746750441) := rfl
  have hBridge3 : q11EdgeS001G024082F01LogY = N3.frac (-53329880531) (2145693375021) := rfl
  have hInt4 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53329880531 : Int) * (-53329880531 : Int) * (4604000059609009746750441 : Int) = (2844076157450732841961 : Int) * 2145693375021 * 2145693375021 := rfl
  have hBridge8 : (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) = N3.frac (2844076157450732841961) (4604000059609009746750441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F01LogY ^ 2) = (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) := pow_two q11EdgeS001G024082F01LogY
  have hBridge10 : (q11EdgeS001G024082F01LogY ^ 2) = N3.frac (2844076157450732841961) (4604000059609009746750441) := hBridge9.trans hBridge8
  have hInt11 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21196816548879765301312103716189074282159133694481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2844076157450732841961 : Int) * (2844076157450732841961 : Int) * (21196816548879765301312103716189074282159133694481 : Int) = (8088769189379725707199418542576239802325521 : Int) * 4604000059609009746750441 * 4604000059609009746750441 := rfl
  have hBridge15 : (q11EdgeS001G024082F01LogP1 * (q11EdgeS001G024082F01LogY ^ 2)) = N3.frac (8088769189379725707199418542576239802325521) (21196816548879765301312103716189074282159133694481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21196816548879765301312103716189074282159133694481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21196816548879765301312103716189074282159133694481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8088769189379725707199418542576239802325521 : Int) * 21196816548879765301312103716189074282159133694481 = (8088769189379725707199418542576239802325521 : Int) * 21196816548879765301312103716189074282159133694481 := rfl
  have hBridge19 : (q11EdgeS001G024082F01LogP1 * (q11EdgeS001G024082F01LogY ^ 2)) = q11EdgeS001G024082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F01LogY ^ 2) 1 q11EdgeS001G024082F01LogP1 q11EdgeS001G024082F01LogP2 q11EdgeS001G024082F01LogP1_exact hBridge19
theorem q11EdgeS001G024082F01LogP3_exact : (q11EdgeS001G024082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G024082F01LogP3 := by
  have hBridge1 : q11EdgeS001G024082F01LogP3 = N3.frac (23005075594636969427741527508005417454370516673318023937169986681) (97590144654563683709495900945198194953619954818212923410612697860646016121) := rfl
  have hBridge2 : q11EdgeS001G024082F01LogP2 = N3.frac (8088769189379725707199418542576239802325521) (21196816548879765301312103716189074282159133694481) := rfl
  have hBridge3 : q11EdgeS001G024082F01LogY = N3.frac (-53329880531) (2145693375021) := rfl
  have hInt4 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53329880531 : Int) * (-53329880531 : Int) * (4604000059609009746750441 : Int) = (2844076157450732841961 : Int) * 2145693375021 * 2145693375021 := rfl
  have hBridge8 : (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) = N3.frac (2844076157450732841961) (4604000059609009746750441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F01LogY ^ 2) = (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) := pow_two q11EdgeS001G024082F01LogY
  have hBridge10 : (q11EdgeS001G024082F01LogY ^ 2) = N3.frac (2844076157450732841961) (4604000059609009746750441) := hBridge9.trans hBridge8
  have hInt11 : (21196816548879765301312103716189074282159133694481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97590144654563683709495900945198194953619954818212923410612697860646016121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8088769189379725707199418542576239802325521 : Int) * (2844076157450732841961 : Int) * (97590144654563683709495900945198194953619954818212923410612697860646016121 : Int) = (23005075594636969427741527508005417454370516673318023937169986681 : Int) * 21196816548879765301312103716189074282159133694481 * 4604000059609009746750441 := rfl
  have hBridge15 : (q11EdgeS001G024082F01LogP2 * (q11EdgeS001G024082F01LogY ^ 2)) = N3.frac (23005075594636969427741527508005417454370516673318023937169986681) (97590144654563683709495900945198194953619954818212923410612697860646016121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97590144654563683709495900945198194953619954818212923410612697860646016121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97590144654563683709495900945198194953619954818212923410612697860646016121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23005075594636969427741527508005417454370516673318023937169986681 : Int) * 97590144654563683709495900945198194953619954818212923410612697860646016121 = (23005075594636969427741527508005417454370516673318023937169986681 : Int) * 97590144654563683709495900945198194953619954818212923410612697860646016121 := rfl
  have hBridge19 : (q11EdgeS001G024082F01LogP2 * (q11EdgeS001G024082F01LogY ^ 2)) = q11EdgeS001G024082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F01LogY ^ 2) 2 q11EdgeS001G024082F01LogP2 q11EdgeS001G024082F01LogP3 q11EdgeS001G024082F01LogP2_exact hBridge19
theorem q11EdgeS001G024082F01LogP4_exact : (q11EdgeS001G024082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G024082F01LogP4 := by
  have hBridge1 : q11EdgeS001G024082F01LogP4 = N3.frac (65428186999058744922475975984520044936229361902147366978512993524204919517279647921441) (449305031806863083699191199313410507122473900276207682740584183350512649284869328408003172249859361) := rfl
  have hBridge2 : q11EdgeS001G024082F01LogP3 = N3.frac (23005075594636969427741527508005417454370516673318023937169986681) (97590144654563683709495900945198194953619954818212923410612697860646016121) := rfl
  have hBridge3 : q11EdgeS001G024082F01LogY = N3.frac (-53329880531) (2145693375021) := rfl
  have hInt4 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53329880531 : Int) * (-53329880531 : Int) * (4604000059609009746750441 : Int) = (2844076157450732841961 : Int) * 2145693375021 * 2145693375021 := rfl
  have hBridge8 : (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) = N3.frac (2844076157450732841961) (4604000059609009746750441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F01LogY ^ 2) = (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) := pow_two q11EdgeS001G024082F01LogY
  have hBridge10 : (q11EdgeS001G024082F01LogY ^ 2) = N3.frac (2844076157450732841961) (4604000059609009746750441) := hBridge9.trans hBridge8
  have hInt11 : (97590144654563683709495900945198194953619954818212923410612697860646016121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (449305031806863083699191199313410507122473900276207682740584183350512649284869328408003172249859361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23005075594636969427741527508005417454370516673318023937169986681 : Int) * (2844076157450732841961 : Int) * (449305031806863083699191199313410507122473900276207682740584183350512649284869328408003172249859361 : Int) = (65428186999058744922475975984520044936229361902147366978512993524204919517279647921441 : Int) * 97590144654563683709495900945198194953619954818212923410612697860646016121 * 4604000059609009746750441 := rfl
  have hBridge15 : (q11EdgeS001G024082F01LogP3 * (q11EdgeS001G024082F01LogY ^ 2)) = N3.frac (65428186999058744922475975984520044936229361902147366978512993524204919517279647921441) (449305031806863083699191199313410507122473900276207682740584183350512649284869328408003172249859361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (449305031806863083699191199313410507122473900276207682740584183350512649284869328408003172249859361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (449305031806863083699191199313410507122473900276207682740584183350512649284869328408003172249859361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65428186999058744922475975984520044936229361902147366978512993524204919517279647921441 : Int) * 449305031806863083699191199313410507122473900276207682740584183350512649284869328408003172249859361 = (65428186999058744922475975984520044936229361902147366978512993524204919517279647921441 : Int) * 449305031806863083699191199313410507122473900276207682740584183350512649284869328408003172249859361 := rfl
  have hBridge19 : (q11EdgeS001G024082F01LogP3 * (q11EdgeS001G024082F01LogY ^ 2)) = q11EdgeS001G024082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F01LogY ^ 2) 3 q11EdgeS001G024082F01LogP3 q11EdgeS001G024082F01LogP4 q11EdgeS001G024082F01LogP3_exact hBridge19
theorem q11EdgeS001G024082F01LogP5_exact : (q11EdgeS001G024082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G024082F01LogP5 := by
  have hBridge1 : q11EdgeS001G024082F01LogP5 = N3.frac (186082746669250990546800236833775436171948418465899580825406399703744981174129468571685689137453588396385801) (2068600393221425657590394744925818046376690007237964402908241868746496382025224568446244395489474880764613705564689014728201) := rfl
  have hBridge2 : q11EdgeS001G024082F01LogP4 = N3.frac (65428186999058744922475975984520044936229361902147366978512993524204919517279647921441) (449305031806863083699191199313410507122473900276207682740584183350512649284869328408003172249859361) := rfl
  have hBridge3 : q11EdgeS001G024082F01LogY = N3.frac (-53329880531) (2145693375021) := rfl
  have hInt4 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53329880531 : Int) * (-53329880531 : Int) * (4604000059609009746750441 : Int) = (2844076157450732841961 : Int) * 2145693375021 * 2145693375021 := rfl
  have hBridge8 : (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) = N3.frac (2844076157450732841961) (4604000059609009746750441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F01LogY ^ 2) = (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) := pow_two q11EdgeS001G024082F01LogY
  have hBridge10 : (q11EdgeS001G024082F01LogY ^ 2) = N3.frac (2844076157450732841961) (4604000059609009746750441) := hBridge9.trans hBridge8
  have hInt11 : (449305031806863083699191199313410507122473900276207682740584183350512649284869328408003172249859361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2068600393221425657590394744925818046376690007237964402908241868746496382025224568446244395489474880764613705564689014728201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65428186999058744922475975984520044936229361902147366978512993524204919517279647921441 : Int) * (2844076157450732841961 : Int) * (2068600393221425657590394744925818046376690007237964402908241868746496382025224568446244395489474880764613705564689014728201 : Int) = (186082746669250990546800236833775436171948418465899580825406399703744981174129468571685689137453588396385801 : Int) * 449305031806863083699191199313410507122473900276207682740584183350512649284869328408003172249859361 * 4604000059609009746750441 := rfl
  have hBridge15 : (q11EdgeS001G024082F01LogP4 * (q11EdgeS001G024082F01LogY ^ 2)) = N3.frac (186082746669250990546800236833775436171948418465899580825406399703744981174129468571685689137453588396385801) (2068600393221425657590394744925818046376690007237964402908241868746496382025224568446244395489474880764613705564689014728201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2068600393221425657590394744925818046376690007237964402908241868746496382025224568446244395489474880764613705564689014728201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2068600393221425657590394744925818046376690007237964402908241868746496382025224568446244395489474880764613705564689014728201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (186082746669250990546800236833775436171948418465899580825406399703744981174129468571685689137453588396385801 : Int) * 2068600393221425657590394744925818046376690007237964402908241868746496382025224568446244395489474880764613705564689014728201 = (186082746669250990546800236833775436171948418465899580825406399703744981174129468571685689137453588396385801 : Int) * 2068600393221425657590394744925818046376690007237964402908241868746496382025224568446244395489474880764613705564689014728201 := rfl
  have hBridge19 : (q11EdgeS001G024082F01LogP4 * (q11EdgeS001G024082F01LogY ^ 2)) = q11EdgeS001G024082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F01LogY ^ 2) 4 q11EdgeS001G024082F01LogP4 q11EdgeS001G024082F01LogP5 q11EdgeS001G024082F01LogP4_exact hBridge19
theorem q11EdgeS001G024082F01LogP6_exact : (q11EdgeS001G024082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G024082F01LogP6 := by
  have hBridge1 : q11EdgeS001G024082F01LogP6 = N3.frac (529233503114961512508927252081267506431949323891778184703666931064507013257021570615217931753420168573609964262087261665717395761) (9523836333698664729213934312648245403696346189591258560199145823588994885162153488845849206607760149239636198735391549735236790210141738948591886641) := rfl
  have hBridge2 : q11EdgeS001G024082F01LogP5 = N3.frac (186082746669250990546800236833775436171948418465899580825406399703744981174129468571685689137453588396385801) (2068600393221425657590394744925818046376690007237964402908241868746496382025224568446244395489474880764613705564689014728201) := rfl
  have hBridge3 : q11EdgeS001G024082F01LogY = N3.frac (-53329880531) (2145693375021) := rfl
  have hInt4 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53329880531 : Int) * (-53329880531 : Int) * (4604000059609009746750441 : Int) = (2844076157450732841961 : Int) * 2145693375021 * 2145693375021 := rfl
  have hBridge8 : (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) = N3.frac (2844076157450732841961) (4604000059609009746750441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F01LogY ^ 2) = (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) := pow_two q11EdgeS001G024082F01LogY
  have hBridge10 : (q11EdgeS001G024082F01LogY ^ 2) = N3.frac (2844076157450732841961) (4604000059609009746750441) := hBridge9.trans hBridge8
  have hInt11 : (2068600393221425657590394744925818046376690007237964402908241868746496382025224568446244395489474880764613705564689014728201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9523836333698664729213934312648245403696346189591258560199145823588994885162153488845849206607760149239636198735391549735236790210141738948591886641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (186082746669250990546800236833775436171948418465899580825406399703744981174129468571685689137453588396385801 : Int) * (2844076157450732841961 : Int) * (9523836333698664729213934312648245403696346189591258560199145823588994885162153488845849206607760149239636198735391549735236790210141738948591886641 : Int) = (529233503114961512508927252081267506431949323891778184703666931064507013257021570615217931753420168573609964262087261665717395761 : Int) * 2068600393221425657590394744925818046376690007237964402908241868746496382025224568446244395489474880764613705564689014728201 * 4604000059609009746750441 := rfl
  have hBridge15 : (q11EdgeS001G024082F01LogP5 * (q11EdgeS001G024082F01LogY ^ 2)) = N3.frac (529233503114961512508927252081267506431949323891778184703666931064507013257021570615217931753420168573609964262087261665717395761) (9523836333698664729213934312648245403696346189591258560199145823588994885162153488845849206607760149239636198735391549735236790210141738948591886641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9523836333698664729213934312648245403696346189591258560199145823588994885162153488845849206607760149239636198735391549735236790210141738948591886641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9523836333698664729213934312648245403696346189591258560199145823588994885162153488845849206607760149239636198735391549735236790210141738948591886641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (529233503114961512508927252081267506431949323891778184703666931064507013257021570615217931753420168573609964262087261665717395761 : Int) * 9523836333698664729213934312648245403696346189591258560199145823588994885162153488845849206607760149239636198735391549735236790210141738948591886641 = (529233503114961512508927252081267506431949323891778184703666931064507013257021570615217931753420168573609964262087261665717395761 : Int) * 9523836333698664729213934312648245403696346189591258560199145823588994885162153488845849206607760149239636198735391549735236790210141738948591886641 := rfl
  have hBridge19 : (q11EdgeS001G024082F01LogP5 * (q11EdgeS001G024082F01LogY ^ 2)) = q11EdgeS001G024082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F01LogY ^ 2) 5 q11EdgeS001G024082F01LogP5 q11EdgeS001G024082F01LogP6 q11EdgeS001G024082F01LogP5_exact hBridge19
def q11EdgeS001G024082F01LogPositive : QI := ⟨((374228364875 : Rat) / 137438953472), ((1496913459501 : Rat) / 549755813888)⟩
theorem q11EdgeS001G024082F01LogPositive_exact : logPos q11EdgeS001G024082F01LogArgument q11EdgeS001G024082F01LogK = q11EdgeS001G024082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G024082F01LogArgument q11EdgeS001G024082F01LogK q11EdgeS001G024082F01LogDown q11EdgeS001G024082F01LogUp q11EdgeS001G024082F01LogY q11EdgeS001G024082F01LogH0 q11EdgeS001G024082F01LogP6 q11EdgeS001G024082F01LogPositive
    q11EdgeS001G024082F01LogDown_exact q11EdgeS001G024082F01LogUp_exact q11EdgeS001G024082F01LogY_exact q11EdgeS001G024082F01LogH0_exact q11EdgeS001G024082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F01LogDown = N3.frac (1046181747245) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G024082F01LogUp = N3.frac (523090873623) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G024082F01LogY = N3.frac (-53329880531) (2145693375021) := rfl
  have hBridge7 : q11EdgeS001G024082F01LogH0 = N3.frac (37932152568641474581308296967313948112873747687042708140898726501945803504294759633516693071422797964212662989439179092069052) (37924340542392803722490570323639997516905983466029347386651100927019100337129117088181147250640372814017917935352631936683685) := rfl
  have hBridge8 : q11EdgeS001G024082F01LogP6 = N3.frac (529233503114961512508927252081267506431949323891778184703666931064507013257021570615217931753420168573609964262087261665717395761) (9523836333698664729213934312648245403696346189591258560199145823588994885162153488845849206607760149239636198735391549735236790210141738948591886641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1046181747245 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1046181747244 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G024082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2145693375021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2145693375020 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-53329880531 : Int) * 1 < (0 : Int) * 2145693375021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53329880530 rfl
  have hBridge16 : q11EdgeS001G024082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G024082F01LogY) = N3.frac (53329880531) (2145693375021) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-53329880531) (2145693375021))
  have hInt18 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37924340542392803722490570323639997516905983466029347386651100927019100337129117088181147250640372814017917935352631936683685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81374006253852556746413604121578250533838059168773733895897446990680915211305614162789289914450316546831801474274196911998007645757232385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-53329880531 : Int) * (37932152568641474581308296967313948112873747687042708140898726501945803504294759633516693071422797964212662989439179092069052 : Int) * (81374006253852556746413604121578250533838059168773733895897446990680915211305614162789289914450316546831801474274196911998007645757232385 : Int) = (-2022917164769314616392844722945922464829489867236225201848830199318813239920840676664806584893173265621211330704156735670755592762426612 : Int) * 2145693375021 * 37924340542392803722490570323639997516905983466029347386651100927019100337129117088181147250640372814017917935352631936683685 := rfl
  have hBridge22 : (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogH0) = N3.frac (-2022917164769314616392844722945922464829489867236225201848830199318813239920840676664806584893173265621211330704156735670755592762426612) (81374006253852556746413604121578250533838059168773733895897446990680915211305614162789289914450316546831801474274196911998007645757232385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (81374006253852556746413604121578250533838059168773733895897446990680915211305614162789289914450316546831801474274196911998007645757232385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81374006253852556746413604121578250533838059168773733895897446990680915211305614162789289914450316546831801474274196911998007645757232385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2022917164769314616392844722945922464829489867236225201848830199318813239920840676664806584893173265621211330704156735670755592762426612 : Int) * (81374006253852556746413604121578250533838059168773733895897446990680915211305614162789289914450316546831801474274196911998007645757232385 : Int) = (-4045834329538629232785689445891844929658979734472450403697660398637626479841681353329613169786346531242422661408313471341511185524853224 : Int) * 1 * 81374006253852556746413604121578250533838059168773733895897446990680915211305614162789289914450316546831801474274196911998007645757232385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogH0)) = N3.frac (-4045834329538629232785689445891844929658979734472450403697660398637626479841681353329613169786346531242422661408313471341511185524853224) (81374006253852556746413604121578250533838059168773733895897446990680915211305614162789289914450316546831801474274196911998007645757232385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9523836333698664729213934312648245403696346189591258560199145823588994885162153488845849206607760149239636198735391549735236790210141738948591886641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20435232526001514718828179771648011488651063684190080720512762304098007110296687434338080262133040009151261642170745386471323807354605959667386053262265132994461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53329880531 : Int) * (529233503114961512508927252081267506431949323891778184703666931064507013257021570615217931753420168573609964262087261665717395761 : Int) * (20435232526001514718828179771648011488651063684190080720512762304098007110296687434338080262133040009151261642170745386471323807354605959667386053262265132994461 : Int) = (28223959494123513820764152424464117221068131524594754563398609071285571671408593557799552470938808940676500073488293237329644774342575829091 : Int) * 2145693375021 * 9523836333698664729213934312648245403696346189591258560199145823588994885162153488845849206607760149239636198735391549735236790210141738948591886641 := rfl
  have hBridge32 : ((-q11EdgeS001G024082F01LogY) * q11EdgeS001G024082F01LogP6) = N3.frac (28223959494123513820764152424464117221068131524594754563398609071285571671408593557799552470938808940676500073488293237329644774342575829091) (20435232526001514718828179771648011488651063684190080720512762304098007110296687434338080262133040009151261642170745386471323807354605959667386053262265132994461) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2145693375021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-53329880531 : Int) * (-53329880531 : Int) * (4604000059609009746750441 : Int) = (2844076157450732841961 : Int) * 2145693375021 * 2145693375021 := rfl
  have hBridge37 : (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) = N3.frac (2844076157450732841961) (4604000059609009746750441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G024082F01LogY ^ 2) = (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogY) := pow_two q11EdgeS001G024082F01LogY
  have hBridge39 : (q11EdgeS001G024082F01LogY ^ 2) = N3.frac (2844076157450732841961) (4604000059609009746750441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4604000059609009746750441 - (2844076157450732841961 : Int) * 1) * (4604000059609009746750441 : Int) = (4601155983451559013908480 : Int) * 1 * 4604000059609009746750441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G024082F01LogY ^ 2)) = N3.frac (4601155983451559013908480) (4604000059609009746750441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20435232526001514718828179771648011488651063684190080720512762304098007110296687434338080262133040009151261642170745386471323807354605959667386053262265132994461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4604000059609009746750441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20422608860309360416111642558365284507254710969993235561823274821869117960935880514152097709931064158420903446923438281710584379035657724810580850967259989934080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4601155983451559013908480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (28223959494123513820764152424464117221068131524594754563398609071285571671408593557799552470938808940676500073488293237329644774342575829091 : Int) * 4604000059609009746750441 * (20422608860309360416111642558365284507254710969993235561823274821869117960935880514152097709931064158420903446923438281710584379035657724810580850967259989934080 : Int) = (28223959494123513820764152424464117221068131524594754563398609071285571671408593557799552470938808940676500073488293237329644774342575829091 : Int) * 20435232526001514718828179771648011488651063684190080720512762304098007110296687434338080262133040009151261642170745386471323807354605959667386053262265132994461 * (4601155983451559013908480 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G024082F01LogY) * q11EdgeS001G024082F01LogP6) / ((1 : Rat) - (q11EdgeS001G024082F01LogY ^ 2))) = N3.frac (28223959494123513820764152424464117221068131524594754563398609071285571671408593557799552470938808940676500073488293237329644774342575829091) (20422608860309360416111642558365284507254710969993235561823274821869117960935880514152097709931064158420903446923438281710584379035657724810580850967259989934080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20422608860309360416111642558365284507254710969993235561823274821869117960935880514152097709931064158420903446923438281710584379035657724810580850967259989934080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10211304430154680208055821279182642253627355484996617780911637410934558980467940257076048854965532079210451723461719140855292189517828862405290425483629994967040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (28223959494123513820764152424464117221068131524594754563398609071285571671408593557799552470938808940676500073488293237329644774342575829091 : Int) * (10211304430154680208055821279182642253627355484996617780911637410934558980467940257076048854965532079210451723461719140855292189517828862405290425483629994967040 : Int) = (28223959494123513820764152424464117221068131524594754563398609071285571671408593557799552470938808940676500073488293237329644774342575829091 : Int) * 1 * 20422608860309360416111642558365284507254710969993235561823274821869117960935880514152097709931064158420903446923438281710584379035657724810580850967259989934080 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G024082F01LogY) * q11EdgeS001G024082F01LogP6) / ((1 : Rat) - (q11EdgeS001G024082F01LogY ^ 2)))) = N3.frac (28223959494123513820764152424464117221068131524594754563398609071285571671408593557799552470938808940676500073488293237329644774342575829091) (10211304430154680208055821279182642253627355484996617780911637410934558980467940257076048854965532079210451723461719140855292189517828862405290425483629994967040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G024082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G024082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G024082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G024082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((523090873623 : Int) * 1099511627776 - (1046181747245 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G024082F01LogUp - q11EdgeS001G024082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1046181747245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1046181747245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1046181747245 : Int) = (1 : Int) * 1099511627776 * (1046181747245 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G024082F01LogUp - q11EdgeS001G024082F01LogDown) / q11EdgeS001G024082F01LogDown) = N3.frac (1) (1046181747245) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (81374006253852556746413604121578250533838059168773733895897446990680915211305614162789289914450316546831801474274196911998007645757232385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10211304430154680208055821279182642253627355484996617780911637410934558980467940257076048854965532079210451723461719140855292189517828862405290425483629994967040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (112324348731701482288614034071009064789900910334962795590028011520280148785147342827836537404620852871314968958078910549408214084696117486458194680319929944637440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4045834329538629232785689445891844929658979734472450403697660398637626479841681353329613169786346531242422661408313471341511185524853224 : Int) * 10211304430154680208055821279182642253627355484996617780911637410934558980467940257076048854965532079210451723461719140855292189517828862405290425483629994967040 - (28223959494123513820764152424464117221068131524594754563398609071285571671408593557799552470938808940676500073488293237329644774342575829091 : Int) * 81374006253852556746413604121578250533838059168773733895897446990680915211305614162789289914450316546831801474274196911998007645757232385) * (112324348731701482288614034071009064789900910334962795590028011520280148785147342827836537404620852871314968958078910549408214084696117486458194680319929944637440 : Int) = (-5584654450023117145610697899687595888364768767849111225679617593406255985020992118336052750329886000065029222669810959953435677235042007444477457305246304801857 : Int) * 81374006253852556746413604121578250533838059168773733895897446990680915211305614162789289914450316546831801474274196911998007645757232385 * 10211304430154680208055821279182642253627355484996617780911637410934558980467940257076048854965532079210451723461719140855292189517828862405290425483629994967040 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082F01LogY) * q11EdgeS001G024082F01LogP6) / ((1 : Rat) - (q11EdgeS001G024082F01LogY ^ 2))))) = N3.frac (-5584654450023117145610697899687595888364768767849111225679617593406255985020992118336052750329886000065029222669810959953435677235042007444477457305246304801857) (112324348731701482288614034071009064789900910334962795590028011520280148785147342827836537404620852871314968958078910549408214084696117486458194680319929944637440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G024082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (112324348731701482288614034071009064789900910334962795590028011520280148785147342827836537404620852871314968958078910549408214084696117486458194680319929944637440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10712084649248264531003383071041971663465586694237021979334641601589217070116743357452062359296880042201516052062884383145162018270122288366145580322258944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5584654450023117145610697899687595888364768767849111225679617593406255985020992118336052750329886000065029222669810959953435677235042007444477457305246304801857 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 112324348731701482288614034071009064789900910334962795590028011520280148785147342827836537404620852871314968958078910549408214084696117486458194680319929944637440) * (10712084649248264531003383071041971663465586694237021979334641601589217070116743357452062359296880042201516052062884383145162018270122288366145580322258944000000000000000000000 : Int) = (29167610938684529102098727175444597109010950935113107565309586943733097814396120841234677791238135274756978571323919487648559956293213803376240317002055164500999443748846061967 : Int) * 112324348731701482288614034071009064789900910334962795590028011520280148785147342827836537404620852871314968958078910549408214084696117486458194680319929944637440 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082F01LogY) * q11EdgeS001G024082F01LogP6) / ((1 : Rat) - (q11EdgeS001G024082F01LogY ^ 2))))) + ((q11EdgeS001G024082F01LogK : Rat) * L2.lo)) = N3.frac (29167610938684529102098727175444597109010950935113107565309586943733097814396120841234677791238135274756978571323919487648559956293213803376240317002055164500999443748846061967) (10712084649248264531003383071041971663465586694237021979334641601589217070116743357452062359296880042201516052062884383145162018270122288366145580322258944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (81374006253852556746413604121578250533838059168773733895897446990680915211305614162789289914450316546831801474274196911998007645757232385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10211304430154680208055821279182642253627355484996617780911637410934558980467940257076048854965532079210451723461719140855292189517828862405290425483629994967040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (22464869746340296457722806814201812957980182066992559118005602304056029757029468565567307480924170574262993791615782109881642816939223497291638936063985988927488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4045834329538629232785689445891844929658979734472450403697660398637626479841681353329613169786346531242422661408313471341511185524853224 : Int) * 10211304430154680208055821279182642253627355484996617780911637410934558980467940257076048854965532079210451723461719140855292189517828862405290425483629994967040 + (28223959494123513820764152424464117221068131524594754563398609071285571671408593557799552470938808940676500073488293237329644774342575829091 : Int) * 81374006253852556746413604121578250533838059168773733895897446990680915211305614162789289914450316546831801474274196911998007645757232385) * (22464869746340296457722806814201812957980182066992559118005602304056029757029468565567307480924170574262993791615782109881642816939223497291638936063985988927488 : Int) = (-1116930890004623428997954158163375716861591482902180129363223739973034276925244543753554034711779388358687813661831432651710535123659911244645054453941927312371 : Int) * 81374006253852556746413604121578250533838059168773733895897446990680915211305614162789289914450316546831801474274196911998007645757232385 * 10211304430154680208055821279182642253627355484996617780911637410934558980467940257076048854965532079210451723461719140855292189517828862405290425483629994967040 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082F01LogY) * q11EdgeS001G024082F01LogP6) / ((1 : Rat) - (q11EdgeS001G024082F01LogY ^ 2))))) = N3.frac (-1116930890004623428997954158163375716861591482902180129363223739973034276925244543753554034711779388358687813661831432651710535123659911244645054453941927312371) (22464869746340296457722806814201812957980182066992559118005602304056029757029468565567307480924170574262993791615782109881642816939223497291638936063985988927488) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (22464869746340296457722806814201812957980182066992559118005602304056029757029468565567307480924170574262993791615782109881642816939223497291638936063985988927488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1046181747245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (112324348731701482288614034071009064789900910334962795590028011520280148785147342827836537404620852871314968958078910549408214084696117486458194680319929944637440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1116930890004623428997954158163375716861591482902180129363223739973034276925244543753554034711779388358687813661831432651710535123659911244645054453941927312371 : Int) * 1046181747245 + (1 : Int) * 22464869746340296457722806814201812957980182066992559118005602304056029757029468565567307480924170574262993791615782109881642816939223497291638936063985988927488) * (112324348731701482288614034071009064789900910334962795590028011520280148785147342827836537404620852871314968958078910549408214084696117486458194680319929944637440 : Int) = (-5584654449915751145699977396569660225526516576690158296329591888266317382943319223823850083767293919870635331512334561608958637016460257809958758478002373290943 : Int) * 22464869746340296457722806814201812957980182066992559118005602304056029757029468565567307480924170574262993791615782109881642816939223497291638936063985988927488 * 1046181747245 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082F01LogY) * q11EdgeS001G024082F01LogP6) / ((1 : Rat) - (q11EdgeS001G024082F01LogY ^ 2))))) + ((q11EdgeS001G024082F01LogUp - q11EdgeS001G024082F01LogDown) / q11EdgeS001G024082F01LogDown)) = N3.frac (-5584654449915751145699977396569660225526516576690158296329591888266317382943319223823850083767293919870635331512334561608958637016460257809958758478002373290943) (112324348731701482288614034071009064789900910334962795590028011520280148785147342827836537404620852871314968958078910549408214084696117486458194680319929944637440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G024082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (112324348731701482288614034071009064789900910334962795590028011520280148785147342827836537404620852871314968958078910549408214084696117486458194680319929944637440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10712084649248264531003383071041971663465586694237021979334641601589217070116743357452062359296880042201516052062884383145162018270122288366145580322258944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5584654449915751145699977396569660225526516576690158296329591888266317382943319223823850083767293919870635331512334561608958637016460257809958758478002373290943 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 112324348731701482288614034071009064789900910334962795590028011520280148785147342827836537404620852871314968958078910549408214084696117486458194680319929944637440) * (10712084649248264531003383071041971663465586694237021979334641601589217070116743357452062359296880042201516052062884383145162018270122288366145580322258944000000000000000000000 : Int) = (29167610938694768321798588501475780503633058281403981015446689962158065559646611501005006624026906088842532698137422734893369766555025764724979135663366161649202986336248378993 : Int) * 112324348731701482288614034071009064789900910334962795590028011520280148785147342827836537404620852871314968958078910549408214084696117486458194680319929944637440 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082F01LogY) * q11EdgeS001G024082F01LogP6) / ((1 : Rat) - (q11EdgeS001G024082F01LogY ^ 2))))) + ((q11EdgeS001G024082F01LogUp - q11EdgeS001G024082F01LogDown) / q11EdgeS001G024082F01LogDown)) + ((q11EdgeS001G024082F01LogK : Rat) * L2.hi)) = N3.frac (29167610938694768321798588501475780503633058281403981015446689962158065559646611501005006624026906088842532698137422734893369766555025764724979135663366161649202986336248378993) (10712084649248264531003383071041971663465586694237021979334641601589217070116743357452062359296880042201516052062884383145162018270122288366145580322258944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10712084649248264531003383071041971663465586694237021979334641601589217070116743357452062359296880042201516052062884383145162018270122288366145580322258944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2993826919000 : Int) * 10712084649248264531003383071041971663465586694237021979334641601589217070116743357452062359296880042201516052062884383145162018270122288366145580322258944000000000000000000000 ≤ (29167610938684529102098727175444597109010950935113107565309586943733097814396120841234677791238135274756978571323919487648559956293213803376240317002055164500999443748846061967 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3962454245776896376471558914652104740863685680612433827104055343890016451515496533469043338175732495444884184140149252821003760154828868232400822127813175164281314983534395392 rfl
  have hInt115 : (29167610938684529102098727175444597109010950935113107565309586943733097814396120841234677791238135274756978571323919487648559956293213803376240317002055164500999443748846061967 : Int) * 1099511627776 < ((2993826919000 : Int)+1) * 10712084649248264531003383071041971663465586694237021979334641601589217070116743357452062359296880042201516052062884383145162018270122288366145580322258944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6749630403471368154531824156389866922601901013624588152230586257699200618601246823983019021121147546756631867922735130324158258115293420133744758194445768835718685016465604607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082F01LogY) * q11EdgeS001G024082F01LogP6) / ((1 : Rat) - (q11EdgeS001G024082F01LogY ^ 2))))) + ((q11EdgeS001G024082F01LogK : Rat) * L2.lo))) = N3.frac (2993826919000) 1099511627776 := root129_rdn_cert (2993826919000 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10712084649248264531003383071041971663465586694237021979334641601589217070116743357452062359296880042201516052062884383145162018270122288366145580322258944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2993826919002 : Int)-1) * 10712084649248264531003383071041971663465586694237021979334641601589217070116743357452062359296880042201516052062884383145162018270122288366145580322258944000000000000000000000 < (29167610938694768321798588501475780503633058281403981015446689962158065559646611501005006624026906088842532698137422734893369766555025764724979135663366161649202986336248378993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4508510715879244591484471800144745793084082119442722009208619042964277568157206422384500348287139352912651487279886518174420095663721490843594950396525255608741659634793709567 rfl
  have hInt119 : (29167610938694768321798588501475780503633058281403981015446689962158065559646611501005006624026906088842532698137422734893369766555025764724979135663366161649202986336248378993 : Int) * 1099511627776 ≤ (2993826919002 : Int) * 10712084649248264531003383071041971663465586694237021979334641601589217070116743357452062359296880042201516052062884383145162018270122288366145580322258944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6203573933369019939518911270897225870381504574794299970126022558624939501959536935067562011009740689288864564782997864970741922606400797522550629925733688391258340365206290432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082F01LogY) * q11EdgeS001G024082F01LogP6) / ((1 : Rat) - (q11EdgeS001G024082F01LogY ^ 2))))) + ((q11EdgeS001G024082F01LogUp - q11EdgeS001G024082F01LogDown) / q11EdgeS001G024082F01LogDown)) + ((q11EdgeS001G024082F01LogK : Rat) * L2.hi))) = N3.frac (2993826919002) 1099511627776 := root129_rup_cert (2993826919002 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G024082F01LogPositive.lo = N3.frac (374228364875) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G024082F01LogPositive.hi = N3.frac (1496913459501) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2993826919000 : Int) * 137438953472 = (374228364875 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082F01LogY) * q11EdgeS001G024082F01LogP6) / ((1 : Rat) - (q11EdgeS001G024082F01LogY ^ 2))))) + ((q11EdgeS001G024082F01LogK : Rat) * L2.lo))) = q11EdgeS001G024082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2993826919002 : Int) * 549755813888 = (1496913459501 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G024082F01LogY * q11EdgeS001G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082F01LogY) * q11EdgeS001G024082F01LogP6) / ((1 : Rat) - (q11EdgeS001G024082F01LogY ^ 2))))) + ((q11EdgeS001G024082F01LogUp - q11EdgeS001G024082F01LogDown) / q11EdgeS001G024082F01LogDown)) + ((q11EdgeS001G024082F01LogK : Rat) * L2.hi))) = q11EdgeS001G024082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G024082F01LogValue : QI := ⟨((374228364875 : Rat) / 137438953472), ((1496913459501 : Rat) / 549755813888)⟩
theorem q11EdgeS001G024082F01LogValue_exact : logI q11EdgeS001G024082F01LogArgument = q11EdgeS001G024082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G024082F01LogArgument q11EdgeS001G024082F01LogK q11EdgeS001G024082F01LogPositive q11EdgeS001G024082F01LogValue q11EdgeS001G024082F01LogK_exact q11EdgeS001G024082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F01LogArgument = N3.frac (23904185219357363405490198153704525897928041) (1570169910151305226732974699985476025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570169910151305226732974699985476025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570169910151305226732974699985476024999999 rfl
  have hInt7 : (0 : Int) * 1570169910151305226732974699985476025000000 < (23904185219357363405490198153704525897928041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23904185219357363405490198153704525897928040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G024082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082F01LogPositive.lo = N3.frac (374228364875) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G024082F01LogPositive.hi = N3.frac (1496913459501) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G024082F01LogValue.lo = N3.frac (374228364875) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G024082F01LogValue.hi = N3.frac (1496913459501) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (374228364875 : Int) * 137438953472 = (374228364875 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G024082F01LogPositive.lo = q11EdgeS001G024082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1496913459501 : Int) * 549755813888 = (1496913459501 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G024082F01LogPositive.hi = q11EdgeS001G024082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G024082F01AtanMagnitude : Rat := ((4887136068378851368429 : Rat) / 141726033275000000000)
def q11EdgeS001G024082F01AtanReduced : Rat := ((141726033275000000000 : Rat) / 4887136068378851368429)
def q11EdgeS001G024082F01AtanRatio : Rat := ((141726033275000000000 : Rat) / 4887136068378851368429)
def q11EdgeS001G024082F01AtanDown : Rat := ((31885631863 : Rat) / 1099511627776)
def q11EdgeS001G024082F01AtanUp : Rat := ((3985703983 : Rat) / 137438953472)
def q11EdgeS001G024082F01AtanIndex : Nat := 0
theorem q11EdgeS001G024082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G024082F01AtanArgument = q11EdgeS001G024082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G024082F01AtanArgument = N3.frac (4887136068378851368429) (141726033275000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt5 : (0 : Int) * 141726033275000000000 ≤ (4887136068378851368429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4887136068378851368429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G024082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G024082F01AtanMagnitude = N3.frac (4887136068378851368429) (141726033275000000000) := rfl
  have hInt8 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4887136068378851368429 : Int) * 141726033275000000000 = (4887136068378851368429 : Int) * 141726033275000000000 := rfl
  have hBridge11 : q11EdgeS001G024082F01AtanArgument = q11EdgeS001G024082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G024082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G024082F01AtanMagnitude = q11EdgeS001G024082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G024082F01AtanMagnitude = N3.frac (4887136068378851368429) (141726033275000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt5 : (1 : Int) * 141726033275000000000 < (4887136068378851368429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4745410035103851368428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G024082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4887136068378851368429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4887136068378851368429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 141726033275000000000 * (4887136068378851368429 : Int) = (141726033275000000000 : Int) * 1 * (4887136068378851368429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G024082F01AtanMagnitude) = N3.frac (141726033275000000000) (4887136068378851368429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G024082F01AtanReduced = N3.frac (141726033275000000000) (4887136068378851368429) := rfl
  have hInt14 : (4887136068378851368429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4887136068378851368429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (141726033275000000000 : Int) * 4887136068378851368429 = (141726033275000000000 : Int) * 4887136068378851368429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G024082F01AtanMagnitude) = q11EdgeS001G024082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G024082F01AtanIndex_exact : atIdx q11EdgeS001G024082F01AtanReduced = q11EdgeS001G024082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G024082F01AtanReduced = N3.frac (141726033275000000000) (4887136068378851368429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4887136068378851368429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4887136068378851368428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (141726033275000000000 : Int) * 8 < (1 : Int) * 4887136068378851368429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3753327802178851368428 rfl
  have hBridge13 : q11EdgeS001G024082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G024082F01AtanIndex]
theorem q11EdgeS001G024082F01AtanRatio_exact : (q11EdgeS001G024082F01AtanReduced - (q11EdgeS001G024082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G024082F01AtanReduced * ((q11EdgeS001G024082F01AtanIndex : Rat) / 4)) = q11EdgeS001G024082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G024082F01AtanReduced = N3.frac (141726033275000000000) (4887136068378851368429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G024082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G024082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G024082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G024082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4887136068378851368429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4887136068378851368429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((141726033275000000000 : Int) * 1 - (0 : Int) * 4887136068378851368429) * (4887136068378851368429 : Int) = (141726033275000000000 : Int) * 4887136068378851368429 * 1 := rfl
  have hBridge16 : (q11EdgeS001G024082F01AtanReduced - ((q11EdgeS001G024082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (141726033275000000000) (4887136068378851368429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4887136068378851368429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141726033275000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4887136068378851368429 * 1 := rfl
  have hBridge22 : (q11EdgeS001G024082F01AtanReduced * ((q11EdgeS001G024082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G024082F01AtanReduced * ((q11EdgeS001G024082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4887136068378851368429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4887136068378851368429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (141726033275000000000 : Int) * 1 * (4887136068378851368429 : Int) = (141726033275000000000 : Int) * 4887136068378851368429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082F01AtanReduced - ((q11EdgeS001G024082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082F01AtanReduced * ((q11EdgeS001G024082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (141726033275000000000) (4887136068378851368429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G024082F01AtanRatio = N3.frac (141726033275000000000) (4887136068378851368429) := rfl
  have hInt35 : (4887136068378851368429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4887136068378851368429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (141726033275000000000 : Int) * 4887136068378851368429 = (141726033275000000000 : Int) * 4887136068378851368429 := rfl
  have hBridge38 : ((q11EdgeS001G024082F01AtanReduced - ((q11EdgeS001G024082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082F01AtanReduced * ((q11EdgeS001G024082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G024082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G024082F01AtanDown_exact : rdn q11EdgeS001G024082F01AtanRatio = q11EdgeS001G024082F01AtanDown := by
  have hBridge1 : q11EdgeS001G024082F01AtanRatio = N3.frac (141726033275000000000) (4887136068378851368429) := rfl
  have hInt2 : 0 < (4887136068378851368429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (31885631863 : Int) * 4887136068378851368429 ≤ (141726033275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3713540297879125346773 rfl
  have hInt4 : (141726033275000000000 : Int) * 1099511627776 < ((31885631863 : Int)+1) * 4887136068378851368429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1173595770499726021655 rfl
  have hBridge5 : (rdn q11EdgeS001G024082F01AtanRatio) = N3.frac (31885631863) 1099511627776 := root129_rdn_cert (31885631863 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082F01AtanDown = N3.frac (31885631863) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31885631863 : Int) * 1099511627776 = (31885631863 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G024082F01AtanRatio) = q11EdgeS001G024082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G024082F01AtanUp_exact : rup q11EdgeS001G024082F01AtanRatio = q11EdgeS001G024082F01AtanUp := by
  have hBridge1 : q11EdgeS001G024082F01AtanRatio = N3.frac (141726033275000000000) (4887136068378851368429) := rfl
  have hInt2 : 0 < (4887136068378851368429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((31885631864 : Int)-1) * 4887136068378851368429 < (141726033275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3713540297879125346772 rfl
  have hInt4 : (141726033275000000000 : Int) * 1099511627776 ≤ (31885631864 : Int) * 4887136068378851368429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1173595770499726021656 rfl
  have hBridge5 : (rup q11EdgeS001G024082F01AtanRatio) = N3.frac (31885631864) 1099511627776 := root129_rup_cert (31885631864 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082F01AtanUp = N3.frac (3985703983) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31885631864 : Int) * 137438953472 = (3985703983 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G024082F01AtanRatio) = q11EdgeS001G024082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G024082F01AtanH0 : Rat := ((8944988843433379860969091939610550392677126524310584955561294445913174166841722177094529132078907154089114943082938792440213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G024082F01AtanH1 : Rat := ((2465820908819866444402602550090087560871924860918906231959342754760785267072318993168167187410860283 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G024082F01AtanH2 : Rat := ((1223689976540723227795606238858274812000652572007588676097478587329357425013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G024082F01AtanH3 : Rat := ((144594085974148019171239397749444423477200042910879 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G024082F01AtanH4 : Rat := ((13289033774087196074111015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G024082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082F01AtanP1 : Rat := ((1016693519302760850769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G024082F01AtanP2 : Rat := ((1033665712192233350659201064980368687891361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G024082F01AtanP3 : Rat := ((1050921230711316440184928965803193928620967781018635685005306609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G024082F01AtanP4 : Rat := ((1068464804561876990595531137473845490107492851716237783480360939414036796220538432321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G024082F01AtanP5 : Rat := ((1086301242401151284059587647808585160950678353749725290574602343981419760165134963595582127119767487304849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G024082F01AtanP6 : Rat := ((1104435433159787996982705030486400630039977342702551226186529159402520469106103320564033483184808029186346267587512490099078881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G024082F01AtanH6_exact : hsum (-q11EdgeS001G024082F01AtanDown ^ 2) 6 0 = q11EdgeS001G024082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G024082F01AtanDown = N3.frac (31885631863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31885631863 : Int) * (31885631863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1016693519302760850769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F01AtanDown ^ 2) = (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) := pow_two q11EdgeS001G024082F01AtanDown
  have hBridge8 : (q11EdgeS001G024082F01AtanDown ^ 2) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F01AtanDown ^ 2)) = N3.frac (-1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G024082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G024082F01AtanH5_exact : hsum (-q11EdgeS001G024082F01AtanDown ^ 2) 5 1 = q11EdgeS001G024082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G024082F01AtanDown = N3.frac (31885631863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31885631863 : Int) * (31885631863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1016693519302760850769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F01AtanDown ^ 2) = (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) := pow_two q11EdgeS001G024082F01AtanDown
  have hBridge8 : (q11EdgeS001G024082F01AtanDown ^ 2) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F01AtanDown ^ 2)) = N3.frac (-1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1016693519302760850769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F01AtanDown ^ 2)) * q11EdgeS001G024082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082F01AtanDown ^ 2)) * q11EdgeS001G024082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082F01AtanDown ^ 2)) * q11EdgeS001G024082F01AtanH6)) = q11EdgeS001G024082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F01AtanDown ^ 2) 5 0 q11EdgeS001G024082F01AtanH6 q11EdgeS001G024082F01AtanH5 q11EdgeS001G024082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_af0e196dbb16d02d : q11EdgeS001G024082F01AtanH4 = N3.frac (13289033774087196074111015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G024082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F01AtanH4_exact : hsum (-q11EdgeS001G024082F01AtanDown ^ 2) 4 2 = q11EdgeS001G024082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G024082F01AtanDown = N3.frac (31885631863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31885631863 : Int) * (31885631863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1016693519302760850769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F01AtanDown ^ 2) = (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) := pow_two q11EdgeS001G024082F01AtanDown
  have hBridge8 : (q11EdgeS001G024082F01AtanDown ^ 2) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F01AtanDown ^ 2)) = N3.frac (-1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F01AtanH4 = N3.frac (13289033774087196074111015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_af0e196dbb16d02d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1016693519302760850769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1016693519302760850769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F01AtanDown ^ 2)) * q11EdgeS001G024082F01AtanH5) = N3.frac (-1016693519302760850769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1016693519302760850769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13289033774087196074111015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082F01AtanDown ^ 2)) * q11EdgeS001G024082F01AtanH5)) = N3.frac (13289033774087196074111015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13289033774087196074111015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13289033774087196074111015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082F01AtanDown ^ 2)) * q11EdgeS001G024082F01AtanH5)) = q11EdgeS001G024082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F01AtanDown ^ 2) 4 1 q11EdgeS001G024082F01AtanH5 q11EdgeS001G024082F01AtanH4 q11EdgeS001G024082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c17e53d5728e2015 : q11EdgeS001G024082F01AtanH3 = N3.frac (144594085974148019171239397749444423477200042910879) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G024082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F01AtanH3_exact : hsum (-q11EdgeS001G024082F01AtanDown ^ 2) 3 3 = q11EdgeS001G024082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G024082F01AtanDown = N3.frac (31885631863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31885631863 : Int) * (31885631863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1016693519302760850769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F01AtanDown ^ 2) = (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) := pow_two q11EdgeS001G024082F01AtanDown
  have hBridge8 : (q11EdgeS001G024082F01AtanDown ^ 2) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F01AtanDown ^ 2)) = N3.frac (-1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F01AtanH3 = N3.frac (144594085974148019171239397749444423477200042910879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c17e53d5728e2015
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F01AtanH4 = N3.frac (13289033774087196074111015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_af0e196dbb16d02d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1016693519302760850769 : Int) * (13289033774087196074111015 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-13510874515909961560771527066799352676754120535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F01AtanDown ^ 2)) * q11EdgeS001G024082F01AtanH4) = N3.frac (-13510874515909961560771527066799352676754120535) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-13510874515909961560771527066799352676754120535 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144594085974148019171239397749444423477200042910879 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082F01AtanDown ^ 2)) * q11EdgeS001G024082F01AtanH4)) = N3.frac (144594085974148019171239397749444423477200042910879) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144594085974148019171239397749444423477200042910879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144594085974148019171239397749444423477200042910879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082F01AtanDown ^ 2)) * q11EdgeS001G024082F01AtanH4)) = q11EdgeS001G024082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F01AtanDown ^ 2) 3 2 q11EdgeS001G024082F01AtanH4 q11EdgeS001G024082F01AtanH3 q11EdgeS001G024082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_86f65fef35ecf1f1 : q11EdgeS001G024082F01AtanH2 = N3.frac (1223689976540723227795606238858274812000652572007588676097478587329357425013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G024082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F01AtanH2_exact : hsum (-q11EdgeS001G024082F01AtanDown ^ 2) 2 4 = q11EdgeS001G024082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G024082F01AtanDown = N3.frac (31885631863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31885631863 : Int) * (31885631863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1016693519302760850769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F01AtanDown ^ 2) = (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) := pow_two q11EdgeS001G024082F01AtanDown
  have hBridge8 : (q11EdgeS001G024082F01AtanDown ^ 2) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F01AtanDown ^ 2)) = N3.frac (-1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F01AtanH2 = N3.frac (1223689976540723227795606238858274812000652572007588676097478587329357425013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_86f65fef35ecf1f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F01AtanH3 = N3.frac (144594085974148019171239397749444423477200042910879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c17e53d5728e2015
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1016693519302760850769 : Int) * (144594085974148019171239397749444423477200042910879 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-147007870139422521123785831313543893558753705443052376158902033285615951 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F01AtanDown ^ 2)) * q11EdgeS001G024082F01AtanH3) = N3.frac (-147007870139422521123785831313543893558753705443052376158902033285615951) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-147007870139422521123785831313543893558753705443052376158902033285615951 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223689976540723227795606238858274812000652572007588676097478587329357425013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082F01AtanDown ^ 2)) * q11EdgeS001G024082F01AtanH3)) = N3.frac (1223689976540723227795606238858274812000652572007588676097478587329357425013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223689976540723227795606238858274812000652572007588676097478587329357425013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223689976540723227795606238858274812000652572007588676097478587329357425013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082F01AtanDown ^ 2)) * q11EdgeS001G024082F01AtanH3)) = q11EdgeS001G024082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F01AtanDown ^ 2) 2 3 q11EdgeS001G024082F01AtanH3 q11EdgeS001G024082F01AtanH2 q11EdgeS001G024082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2edd7eb7d6fc7e64 : q11EdgeS001G024082F01AtanH1 = N3.frac (2465820908819866444402602550090087560871924860918906231959342754760785267072318993168167187410860283) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G024082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F01AtanH1_exact : hsum (-q11EdgeS001G024082F01AtanDown ^ 2) 1 5 = q11EdgeS001G024082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G024082F01AtanDown = N3.frac (31885631863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31885631863 : Int) * (31885631863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1016693519302760850769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F01AtanDown ^ 2) = (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) := pow_two q11EdgeS001G024082F01AtanDown
  have hBridge8 : (q11EdgeS001G024082F01AtanDown ^ 2) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F01AtanDown ^ 2)) = N3.frac (-1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F01AtanH1 = N3.frac (2465820908819866444402602550090087560871924860918906231959342754760785267072318993168167187410860283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2edd7eb7d6fc7e64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F01AtanH2 = N3.frac (1223689976540723227795606238858274812000652572007588676097478587329357425013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_86f65fef35ecf1f1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1016693519302760850769 : Int) * (1223689976540723227795606238858274812000652572007588676097478587329357425013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1244117668784700763647520535745131494198862403027717329490302273878516204320842108354023000884997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F01AtanDown ^ 2)) * q11EdgeS001G024082F01AtanH2) = N3.frac (-1244117668784700763647520535745131494198862403027717329490302273878516204320842108354023000884997) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1244117668784700763647520535745131494198862403027717329490302273878516204320842108354023000884997 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465820908819866444402602550090087560871924860918906231959342754760785267072318993168167187410860283 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082F01AtanDown ^ 2)) * q11EdgeS001G024082F01AtanH2)) = N3.frac (2465820908819866444402602550090087560871924860918906231959342754760785267072318993168167187410860283) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465820908819866444402602550090087560871924860918906231959342754760785267072318993168167187410860283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465820908819866444402602550090087560871924860918906231959342754760785267072318993168167187410860283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082F01AtanDown ^ 2)) * q11EdgeS001G024082F01AtanH2)) = q11EdgeS001G024082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F01AtanDown ^ 2) 1 4 q11EdgeS001G024082F01AtanH2 q11EdgeS001G024082F01AtanH1 q11EdgeS001G024082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_664a6815d8443516 : q11EdgeS001G024082F01AtanH0 = N3.frac (8944988843433379860969091939610550392677126524310584955561294445913174166841722177094529132078907154089114943082938792440213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G024082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F01AtanH0_exact : hsum (-q11EdgeS001G024082F01AtanDown ^ 2) 0 6 = q11EdgeS001G024082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G024082F01AtanDown = N3.frac (31885631863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31885631863 : Int) * (31885631863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1016693519302760850769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F01AtanDown ^ 2) = (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) := pow_two q11EdgeS001G024082F01AtanDown
  have hBridge8 : (q11EdgeS001G024082F01AtanDown ^ 2) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F01AtanDown ^ 2)) = N3.frac (-1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F01AtanH0 = N3.frac (8944988843433379860969091939610550392677126524310584955561294445913174166841722177094529132078907154089114943082938792440213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_664a6815d8443516
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F01AtanH1 = N3.frac (2465820908819866444402602550090087560871924860918906231959342754760785267072318993168167187410860283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2edd7eb7d6fc7e64
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1016693519302760850769 : Int) * (2465820908819866444402602550090087560871924860918906231959342754760785267072318993168167187410860283 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2506984137758402188667991379885751875304047842674516396940224500169843446632562297192017036770431836289547802631272107627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F01AtanDown ^ 2)) * q11EdgeS001G024082F01AtanH1) = N3.frac (-2506984137758402188667991379885751875304047842674516396940224500169843446632562297192017036770431836289547802631272107627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2506984137758402188667991379885751875304047842674516396940224500169843446632562297192017036770431836289547802631272107627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944988843433379860969091939610550392677126524310584955561294445913174166841722177094529132078907154089114943082938792440213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082F01AtanDown ^ 2)) * q11EdgeS001G024082F01AtanH1)) = N3.frac (8944988843433379860969091939610550392677126524310584955561294445913174166841722177094529132078907154089114943082938792440213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944988843433379860969091939610550392677126524310584955561294445913174166841722177094529132078907154089114943082938792440213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944988843433379860969091939610550392677126524310584955561294445913174166841722177094529132078907154089114943082938792440213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082F01AtanDown ^ 2)) * q11EdgeS001G024082F01AtanH1)) = q11EdgeS001G024082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F01AtanDown ^ 2) 0 5 q11EdgeS001G024082F01AtanH1 q11EdgeS001G024082F01AtanH0 q11EdgeS001G024082F01AtanH1_exact hBridge33
theorem q11EdgeS001G024082F01AtanP0_exact : (q11EdgeS001G024082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G024082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G024082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a0678b2d0273f5c0 : q11EdgeS001G024082F01AtanP1 = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G024082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F01AtanP1_exact : (q11EdgeS001G024082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G024082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G024082F01AtanP1 = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a0678b2d0273f5c0
  have hBridge2 : q11EdgeS001G024082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082F01AtanDown = N3.frac (31885631863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31885631863 : Int) * (31885631863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1016693519302760850769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F01AtanDown ^ 2) = (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) := pow_two q11EdgeS001G024082F01AtanDown
  have hBridge10 : (q11EdgeS001G024082F01AtanDown ^ 2) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1016693519302760850769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1016693519302760850769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F01AtanP0 * (q11EdgeS001G024082F01AtanDown ^ 2)) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1016693519302760850769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1016693519302760850769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F01AtanP0 * (q11EdgeS001G024082F01AtanDown ^ 2)) = q11EdgeS001G024082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F01AtanDown ^ 2) 0 q11EdgeS001G024082F01AtanP0 q11EdgeS001G024082F01AtanP1 q11EdgeS001G024082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d51610f95fcf2a60 : q11EdgeS001G024082F01AtanP2 = N3.frac (1033665712192233350659201064980368687891361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G024082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F01AtanP2_exact : (q11EdgeS001G024082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G024082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G024082F01AtanP2 = N3.frac (1033665712192233350659201064980368687891361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d51610f95fcf2a60
  have hBridge2 : q11EdgeS001G024082F01AtanP1 = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a0678b2d0273f5c0
  have hBridge3 : q11EdgeS001G024082F01AtanDown = N3.frac (31885631863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31885631863 : Int) * (31885631863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1016693519302760850769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F01AtanDown ^ 2) = (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) := pow_two q11EdgeS001G024082F01AtanDown
  have hBridge10 : (q11EdgeS001G024082F01AtanDown ^ 2) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1016693519302760850769 : Int) * (1016693519302760850769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1033665712192233350659201064980368687891361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F01AtanP1 * (q11EdgeS001G024082F01AtanDown ^ 2)) = N3.frac (1033665712192233350659201064980368687891361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1033665712192233350659201064980368687891361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1033665712192233350659201064980368687891361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F01AtanP1 * (q11EdgeS001G024082F01AtanDown ^ 2)) = q11EdgeS001G024082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F01AtanDown ^ 2) 1 q11EdgeS001G024082F01AtanP1 q11EdgeS001G024082F01AtanP2 q11EdgeS001G024082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_febb9ab6b358c53d : q11EdgeS001G024082F01AtanP3 = N3.frac (1050921230711316440184928965803193928620967781018635685005306609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G024082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F01AtanP3_exact : (q11EdgeS001G024082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G024082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G024082F01AtanP3 = N3.frac (1050921230711316440184928965803193928620967781018635685005306609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_febb9ab6b358c53d
  have hBridge2 : q11EdgeS001G024082F01AtanP2 = N3.frac (1033665712192233350659201064980368687891361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d51610f95fcf2a60
  have hBridge3 : q11EdgeS001G024082F01AtanDown = N3.frac (31885631863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31885631863 : Int) * (31885631863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1016693519302760850769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F01AtanDown ^ 2) = (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) := pow_two q11EdgeS001G024082F01AtanDown
  have hBridge10 : (q11EdgeS001G024082F01AtanDown ^ 2) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1033665712192233350659201064980368687891361 : Int) * (1016693519302760850769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1050921230711316440184928965803193928620967781018635685005306609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F01AtanP2 * (q11EdgeS001G024082F01AtanDown ^ 2)) = N3.frac (1050921230711316440184928965803193928620967781018635685005306609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1050921230711316440184928965803193928620967781018635685005306609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1050921230711316440184928965803193928620967781018635685005306609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F01AtanP2 * (q11EdgeS001G024082F01AtanDown ^ 2)) = q11EdgeS001G024082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F01AtanDown ^ 2) 2 q11EdgeS001G024082F01AtanP2 q11EdgeS001G024082F01AtanP3 q11EdgeS001G024082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_49a0344e2dd13198 : q11EdgeS001G024082F01AtanP4 = N3.frac (1068464804561876990595531137473845490107492851716237783480360939414036796220538432321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G024082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F01AtanP4_exact : (q11EdgeS001G024082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G024082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G024082F01AtanP4 = N3.frac (1068464804561876990595531137473845490107492851716237783480360939414036796220538432321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_49a0344e2dd13198
  have hBridge2 : q11EdgeS001G024082F01AtanP3 = N3.frac (1050921230711316440184928965803193928620967781018635685005306609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_febb9ab6b358c53d
  have hBridge3 : q11EdgeS001G024082F01AtanDown = N3.frac (31885631863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31885631863 : Int) * (31885631863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1016693519302760850769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F01AtanDown ^ 2) = (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) := pow_two q11EdgeS001G024082F01AtanDown
  have hBridge10 : (q11EdgeS001G024082F01AtanDown ^ 2) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1050921230711316440184928965803193928620967781018635685005306609 : Int) * (1016693519302760850769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1068464804561876990595531137473845490107492851716237783480360939414036796220538432321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F01AtanP3 * (q11EdgeS001G024082F01AtanDown ^ 2)) = N3.frac (1068464804561876990595531137473845490107492851716237783480360939414036796220538432321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1068464804561876990595531137473845490107492851716237783480360939414036796220538432321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1068464804561876990595531137473845490107492851716237783480360939414036796220538432321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F01AtanP3 * (q11EdgeS001G024082F01AtanDown ^ 2)) = q11EdgeS001G024082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F01AtanDown ^ 2) 3 q11EdgeS001G024082F01AtanP3 q11EdgeS001G024082F01AtanP4 q11EdgeS001G024082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_54f899e62aea611b : q11EdgeS001G024082F01AtanP5 = N3.frac (1086301242401151284059587647808585160950678353749725290574602343981419760165134963595582127119767487304849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G024082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F01AtanP5_exact : (q11EdgeS001G024082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G024082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G024082F01AtanP5 = N3.frac (1086301242401151284059587647808585160950678353749725290574602343981419760165134963595582127119767487304849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_54f899e62aea611b
  have hBridge2 : q11EdgeS001G024082F01AtanP4 = N3.frac (1068464804561876990595531137473845490107492851716237783480360939414036796220538432321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_49a0344e2dd13198
  have hBridge3 : q11EdgeS001G024082F01AtanDown = N3.frac (31885631863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31885631863 : Int) * (31885631863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1016693519302760850769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F01AtanDown ^ 2) = (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) := pow_two q11EdgeS001G024082F01AtanDown
  have hBridge10 : (q11EdgeS001G024082F01AtanDown ^ 2) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1068464804561876990595531137473845490107492851716237783480360939414036796220538432321 : Int) * (1016693519302760850769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1086301242401151284059587647808585160950678353749725290574602343981419760165134963595582127119767487304849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F01AtanP4 * (q11EdgeS001G024082F01AtanDown ^ 2)) = N3.frac (1086301242401151284059587647808585160950678353749725290574602343981419760165134963595582127119767487304849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1086301242401151284059587647808585160950678353749725290574602343981419760165134963595582127119767487304849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1086301242401151284059587647808585160950678353749725290574602343981419760165134963595582127119767487304849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F01AtanP4 * (q11EdgeS001G024082F01AtanDown ^ 2)) = q11EdgeS001G024082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F01AtanDown ^ 2) 4 q11EdgeS001G024082F01AtanP4 q11EdgeS001G024082F01AtanP5 q11EdgeS001G024082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_30939f88d2c8ff3c : q11EdgeS001G024082F01AtanP6 = N3.frac (1104435433159787996982705030486400630039977342702551226186529159402520469106103320564033483184808029186346267587512490099078881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G024082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F01AtanP6_exact : (q11EdgeS001G024082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G024082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G024082F01AtanP6 = N3.frac (1104435433159787996982705030486400630039977342702551226186529159402520469106103320564033483184808029186346267587512490099078881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_30939f88d2c8ff3c
  have hBridge2 : q11EdgeS001G024082F01AtanP5 = N3.frac (1086301242401151284059587647808585160950678353749725290574602343981419760165134963595582127119767487304849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_54f899e62aea611b
  have hBridge3 : q11EdgeS001G024082F01AtanDown = N3.frac (31885631863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31885631863 : Int) * (31885631863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1016693519302760850769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F01AtanDown ^ 2) = (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanDown) := pow_two q11EdgeS001G024082F01AtanDown
  have hBridge10 : (q11EdgeS001G024082F01AtanDown ^ 2) = N3.frac (1016693519302760850769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1086301242401151284059587647808585160950678353749725290574602343981419760165134963595582127119767487304849 : Int) * (1016693519302760850769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1104435433159787996982705030486400630039977342702551226186529159402520469106103320564033483184808029186346267587512490099078881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F01AtanP5 * (q11EdgeS001G024082F01AtanDown ^ 2)) = N3.frac (1104435433159787996982705030486400630039977342702551226186529159402520469106103320564033483184808029186346267587512490099078881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1104435433159787996982705030486400630039977342702551226186529159402520469106103320564033483184808029186346267587512490099078881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1104435433159787996982705030486400630039977342702551226186529159402520469106103320564033483184808029186346267587512490099078881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F01AtanP5 * (q11EdgeS001G024082F01AtanDown ^ 2)) = q11EdgeS001G024082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F01AtanDown ^ 2) 5 q11EdgeS001G024082F01AtanP5 q11EdgeS001G024082F01AtanP6 q11EdgeS001G024082F01AtanP5_exact hBridge19
def q11EdgeS001G024082F01AtanSeries : QI := ⟨((4482474589437951113144688785407551730545450800829067019116843301202610647716398253032481001813181015690606624304291343549993280090805901264942112435110695708977 : Rat) / (45045 * 2 ^ 520)), ((4482474589578570276837716913422764362245016620614965029312671743992423920672667718042332980267318381003111898846413927680186449263504176228246328099832954836687 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G024082F01AtanShifted : QI := ⟨((4482474589437951113144688785407551730545450800829067019116843301202610647716398253032481001813181015690606624304291343549993280090805901264942112435110695708977 : Rat) / (45045 * 2 ^ 520)), ((4482474589578570276837716913422764362245016620614965029312671743992423920672667718042332980267318381003111898846413927680186449263504176228246328099832954836687 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G024082F01AtanPositive : QI := ⟨((4546778177891604805213845035665571521024462753341672386061186230959667933082410993248269709050869987749516000673844034873253224354468083200602457427266091954523113859759280557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4546778177894286902924761367042918912500673635977217189754491870713528430621391543657727563516249815391616468776797194876964427930351403304991831502933289175879572385625468499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G024082F01AtanValue : QI := ⟨((1695232128297 : Rat) / 1099511627776), ((1695232128299 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1da0e7143c62b1c6 : q11EdgeS001G024082F01AtanSeries.lo = N3.frac (4482474589437951113144688785407551730545450800829067019116843301202610647716398253032481001813181015690606624304291343549993280090805901264942112435110695708977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe39a97c571e3c1c : q11EdgeS001G024082F01AtanSeries.hi = N3.frac (4482474589578570276837716913422764362245016620614965029312671743992423920672667718042332980267318381003111898846413927680186449263504176228246328099832954836687) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F01AtanSeries_exact : atser q11EdgeS001G024082F01AtanRatio = q11EdgeS001G024082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G024082F01AtanRatio q11EdgeS001G024082F01AtanDown q11EdgeS001G024082F01AtanUp q11EdgeS001G024082F01AtanH0 q11EdgeS001G024082F01AtanP6 q11EdgeS001G024082F01AtanSeries
    q11EdgeS001G024082F01AtanDown_exact q11EdgeS001G024082F01AtanUp_exact q11EdgeS001G024082F01AtanH0_exact q11EdgeS001G024082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F01AtanDown = N3.frac (31885631863) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G024082F01AtanUp = N3.frac (3985703983) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G024082F01AtanH0 = N3.frac (8944988843433379860969091939610550392677126524310584955561294445913174166841722177094529132078907154089114943082938792440213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_664a6815d8443516
  have hBridge7 : q11EdgeS001G024082F01AtanP6 = N3.frac (1104435433159787996982705030486400630039977342702551226186529159402520469106103320564033483184808029186346267587512490099078881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_30939f88d2c8ff3c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (31885631863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31885631863 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G024082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (31885631863 : Int) * (8944988843433379860969091939610550392677126524310584955561294445913174166841722177094529132078907154089114943082938792440213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (285216621280358895212698588007822637411712947374840031767213649234134036345716894727759046856796937382642534170634784611910399155306819 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanH0) = N3.frac (285216621280358895212698588007822637411712947374840031767213649234134036345716894727759046856796937382642534170634784611910399155306819) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31885631863 : Int) * (1104435433159787996982705030486400630039977342702551226186529159402520469106103320564033483184808029186346267587512490099078881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (35215621638185942926916687380007562317385976522274537909082914146423612712239275165946649163236389612962396514339512395213661594963985303 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanP6) = N3.frac (35215621638185942926916687380007562317385976522274537909082914146423612712239275165946649163236389612962396514339512395213661594963985303) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (35215621638185942926916687380007562317385976522274537909082914146423612712239275165946649163236389612962396514339512395213661594963985303 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (35215621638185942926916687380007562317385976522274537909082914146423612712239275165946649163236389612962396514339512395213661594963985303 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanP6) / (13 : Rat)) = N3.frac (35215621638185942926916687380007562317385976522274537909082914146423612712239275165946649163236389612962396514339512395213661594963985303) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((285216621280358895212698588007822637411712947374840031767213649234134036345716894727759046856796937382642534170634784611910399155306819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (35215621638185942926916687380007562317385976522274537909082914146423612712239275165946649163236389612962396514339512395213661594963985303 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4482474589437951113144688785407551730545450800829067019116843301202610647716398253032481001813181015690606624304291343549993280090805901264942112435110695708977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanH0) - ((q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanP6) / (13 : Rat))) = N3.frac (4482474589437951113144688785407551730545450800829067019116843301202610647716398253032481001813181015690606624304291343549993280090805901264942112435110695708977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((285216621280358895212698588007822637411712947374840031767213649234134036345716894727759046856796937382642534170634784611910399155306819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (35215621638185942926916687380007562317385976522274537909082914146423612712239275165946649163236389612962396514339512395213661594963985303 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4482474589437951113388733043360180315028983444372519425976328118501973195426342848067196637908999192590616903005519523567822687935178722163772787288211113858767 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanH0) + ((q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanP6) / (13 : Rat))) = N3.frac (4482474589437951113388733043360180315028983444372519425976328118501973195426342848067196637908999192590616903005519523567822687935178722163772787288211113858767) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3985703983 : Int) * 1099511627776 - (31885631863 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G024082F01AtanUp - q11EdgeS001G024082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4482474589437951113388733043360180315028983444372519425976328118501973195426342848067196637908999192590616903005519523567822687935178722163772787288211113858767 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4482474589578570276837716913422764362245016620614965029312671743992423920672667718042332980267318381003111898846413927680186449263504176228246328099832954836687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanH0) + ((q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G024082F01AtanUp - q11EdgeS001G024082F01AtanDown)) = N3.frac (4482474589578570276837716913422764362245016620614965029312671743992423920672667718042332980267318381003111898846413927680186449263504176228246328099832954836687) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G024082F01AtanSeries.lo = N3.frac (4482474589437951113144688785407551730545450800829067019116843301202610647716398253032481001813181015690606624304291343549993280090805901264942112435110695708977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1da0e7143c62b1c6
  have hBridge52 : q11EdgeS001G024082F01AtanSeries.hi = N3.frac (4482474589578570276837716913422764362245016620614965029312671743992423920672667718042332980267318381003111898846413927680186449263504176228246328099832954836687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe39a97c571e3c1c
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4482474589437951113144688785407551730545450800829067019116843301202610647716398253032481001813181015690606624304291343549993280090805901264942112435110695708977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4482474589437951113144688785407551730545450800829067019116843301202610647716398253032481001813181015690606624304291343549993280090805901264942112435110695708977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanH0) - ((q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanP6) / (13 : Rat))) = q11EdgeS001G024082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4482474589578570276837716913422764362245016620614965029312671743992423920672667718042332980267318381003111898846413927680186449263504176228246328099832954836687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4482474589578570276837716913422764362245016620614965029312671743992423920672667718042332980267318381003111898846413927680186449263504176228246328099832954836687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanH0) + ((q11EdgeS001G024082F01AtanDown * q11EdgeS001G024082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G024082F01AtanUp - q11EdgeS001G024082F01AtanDown)) = q11EdgeS001G024082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_42a9f663cd65b607 : q11EdgeS001G024082F01AtanShifted.lo = N3.frac (4482474589437951113144688785407551730545450800829067019116843301202610647716398253032481001813181015690606624304291343549993280090805901264942112435110695708977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b95228e75313415e : q11EdgeS001G024082F01AtanShifted.hi = N3.frac (4482474589578570276837716913422764362245016620614965029312671743992423920672667718042332980267318381003111898846413927680186449263504176228246328099832954836687) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F01AtanShifted_exact : atanS q11EdgeS001G024082F01AtanReduced = q11EdgeS001G024082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G024082F01AtanReduced q11EdgeS001G024082F01AtanRatio q11EdgeS001G024082F01AtanIndex q11EdgeS001G024082F01AtanSeries q11EdgeS001G024082F01AtanShifted
    q11EdgeS001G024082F01AtanIndex_exact q11EdgeS001G024082F01AtanRatio_exact q11EdgeS001G024082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F01AtanSeries.lo = N3.frac (4482474589437951113144688785407551730545450800829067019116843301202610647716398253032481001813181015690606624304291343549993280090805901264942112435110695708977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1da0e7143c62b1c6
  have hBridge5 : q11EdgeS001G024082F01AtanSeries.hi = N3.frac (4482474589578570276837716913422764362245016620614965029312671743992423920672667718042332980267318381003111898846413927680186449263504176228246328099832954836687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe39a97c571e3c1c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4482474589437951113144688785407551730545450800829067019116843301202610647716398253032481001813181015690606624304291343549993280090805901264942112435110695708977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4482474589437951113144688785407551730545450800829067019116843301202610647716398253032481001813181015690606624304291343549993280090805901264942112435110695708977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G024082F01AtanSeries.lo) = N3.frac (4482474589437951113144688785407551730545450800829067019116843301202610647716398253032481001813181015690606624304291343549993280090805901264942112435110695708977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4482474589578570276837716913422764362245016620614965029312671743992423920672667718042332980267318381003111898846413927680186449263504176228246328099832954836687 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4482474589578570276837716913422764362245016620614965029312671743992423920672667718042332980267318381003111898846413927680186449263504176228246328099832954836687 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G024082F01AtanSeries.hi) = N3.frac (4482474589578570276837716913422764362245016620614965029312671743992423920672667718042332980267318381003111898846413927680186449263504176228246328099832954836687) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G024082F01AtanShifted.lo = N3.frac (4482474589437951113144688785407551730545450800829067019116843301202610647716398253032481001813181015690606624304291343549993280090805901264942112435110695708977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42a9f663cd65b607
  have hBridge17 : q11EdgeS001G024082F01AtanShifted.hi = N3.frac (4482474589578570276837716913422764362245016620614965029312671743992423920672667718042332980267318381003111898846413927680186449263504176228246328099832954836687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b95228e75313415e
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (4482474589437951113144688785407551730545450800829067019116843301202610647716398253032481001813181015690606624304291343549993280090805901264942112435110695708977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4482474589437951113144688785407551730545450800829067019116843301202610647716398253032481001813181015690606624304291343549993280090805901264942112435110695708977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G024082F01AtanSeries.lo) = q11EdgeS001G024082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (4482474589578570276837716913422764362245016620614965029312671743992423920672667718042332980267318381003111898846413927680186449263504176228246328099832954836687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4482474589578570276837716913422764362245016620614965029312671743992423920672667718042332980267318381003111898846413927680186449263504176228246328099832954836687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G024082F01AtanSeries.hi) = q11EdgeS001G024082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G024082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bfe5b5f531320869 : q11EdgeS001G024082F01AtanPositive.lo = N3.frac (4546778177891604805213845035665571521024462753341672386061186230959667933082410993248269709050869987749516000673844034873253224354468083200602457427266091954523113859759280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_77fe7a25e450e8e3 : q11EdgeS001G024082F01AtanPositive.hi = N3.frac (4546778177894286902924761367042918912500673635977217189754491870713528430621391543657727563516249815391616468776797194876964427930351403304991831502933289175879572385625468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F01AtanPositive_exact : atanP q11EdgeS001G024082F01AtanMagnitude = q11EdgeS001G024082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G024082F01AtanMagnitude q11EdgeS001G024082F01AtanReduced q11EdgeS001G024082F01AtanShifted q11EdgeS001G024082F01AtanPositive
    q11EdgeS001G024082F01AtanReduced_exact q11EdgeS001G024082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F01AtanMagnitude = N3.frac (4887136068378851368429) (141726033275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt7 : (1 : Int) * 141726033275000000000 < (4887136068378851368429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4745410035103851368428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G024082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G024082F01AtanShifted.lo = N3.frac (4482474589437951113144688785407551730545450800829067019116843301202610647716398253032481001813181015690606624304291343549993280090805901264942112435110695708977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42a9f663cd65b607
  have hBridge24 : q11EdgeS001G024082F01AtanShifted.hi = N3.frac (4482474589578570276837716913422764362245016620614965029312671743992423920672667718042332980267318381003111898846413927680186449263504176228246328099832954836687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b95228e75313415e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4482474589578570276837716913422764362245016620614965029312671743992423920672667718042332980267318381003111898846413927680186449263504176228246328099832954836687 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4546778177891604805213845035665571521024462753341672386061186230959667933082410993248269709050869987749516000673844034873253224354468083200602457427266091954523113859759280557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082F01AtanShifted.hi) = N3.frac (4546778177891604805213845035665571521024462753341672386061186230959667933082410993248269709050869987749516000673844034873253224354468083200602457427266091954523113859759280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4482474589437951113144688785407551730545450800829067019116843301202610647716398253032481001813181015690606624304291343549993280090805901264942112435110695708977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4546778177894286902924761367042918912500673635977217189754491870713528430621391543657727563516249815391616468776797194876964427930351403304991831502933289175879572385625468499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082F01AtanShifted.lo) = N3.frac (4546778177894286902924761367042918912500673635977217189754491870713528430621391543657727563516249815391616468776797194876964427930351403304991831502933289175879572385625468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G024082F01AtanPositive.lo = N3.frac (4546778177891604805213845035665571521024462753341672386061186230959667933082410993248269709050869987749516000673844034873253224354468083200602457427266091954523113859759280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bfe5b5f531320869
  have hBridge46 : q11EdgeS001G024082F01AtanPositive.hi = N3.frac (4546778177894286902924761367042918912500673635977217189754491870713528430621391543657727563516249815391616468776797194876964427930351403304991831502933289175879572385625468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77fe7a25e450e8e3
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4546778177891604805213845035665571521024462753341672386061186230959667933082410993248269709050869987749516000673844034873253224354468083200602457427266091954523113859759280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4546778177891604805213845035665571521024462753341672386061186230959667933082410993248269709050869987749516000673844034873253224354468083200602457427266091954523113859759280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082F01AtanShifted.hi) = q11EdgeS001G024082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4546778177894286902924761367042918912500673635977217189754491870713528430621391543657727563516249815391616468776797194876964427930351403304991831502933289175879572385625468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4546778177894286902924761367042918912500673635977217189754491870713528430621391543657727563516249815391616468776797194876964427930351403304991831502933289175879572385625468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082F01AtanShifted.lo) = q11EdgeS001G024082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G024082F01AtanValue_exact : atanI q11EdgeS001G024082F01AtanArgument = q11EdgeS001G024082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G024082F01AtanArgument q11EdgeS001G024082F01AtanMagnitude q11EdgeS001G024082F01AtanPositive q11EdgeS001G024082F01AtanValue
    q11EdgeS001G024082F01AtanMagnitude_exact q11EdgeS001G024082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F01AtanArgument = N3.frac (4887136068378851368429) (141726033275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt7 : (0 : Int) * 141726033275000000000 ≤ (4887136068378851368429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4887136068378851368429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G024082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082F01AtanPositive.lo = N3.frac (4546778177891604805213845035665571521024462753341672386061186230959667933082410993248269709050869987749516000673844034873253224354468083200602457427266091954523113859759280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bfe5b5f531320869
  have hBridge10 : q11EdgeS001G024082F01AtanPositive.hi = N3.frac (4546778177894286902924761367042918912500673635977217189754491870713528430621391543657727563516249815391616468776797194876964427930351403304991831502933289175879572385625468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77fe7a25e450e8e3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1695232128297 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4546778177891604805213845035665571521024462753341672386061186230959667933082410993248269709050869987749516000673844034873253224354468083200602457427266091954523113859759280557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1651150335562621259397349942134474335161156087711525903610449222622182982956623398827350902707126265474205876004121251448547570164724119823483617422846080960112748749737951232 rfl
  have hInt13 : (4546778177891604805213845035665571521024462753341672386061186230959667933082410993248269709050869987749516000673844034873253224354468083200602457427266091954523113859759280557 : Int) * 1099511627776 < ((1695232128297 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1297847263091012951297532655737509741070816731568671165235047970895623954224347907666987123469280789703027937726397616523656256257464030778260053082422757439887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G024082F01AtanPositive.lo) = N3.frac (1695232128297) 1099511627776 := root129_rdn_cert (1695232128297 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1695232128299 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4546778177894286902924761367042918912500673635977217189754491870713528430621391543657727563516249815391616468776797194876964427930351403304991831502933289175879572385625468499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1651150356892886045951921839298625406182743333836189474813163658214123038083080961231297405410924841906567770637086028203924968766962901676355357018841147065878453218101428223 rfl
  have hInt17 : (4546778177894286902924761367042918912500673635977217189754491870713528430621391543657727563516249815391616468776797194876964427930351403304991831502933289175879572385625468499 : Int) * 1099511627776 ≤ (1695232128299 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1297847241760748164742960758573358670049229485444007594032333535303683899097890345263040620765482213270666043093432839768278857655225248925388313486427691334121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G024082F01AtanPositive.hi) = N3.frac (1695232128299) 1099511627776 := root129_rup_cert (1695232128299 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G024082F01AtanValue.lo = N3.frac (1695232128297) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G024082F01AtanValue.hi = N3.frac (1695232128299) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1695232128297 : Int) * 1099511627776 = (1695232128297 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G024082F01AtanPositive.lo) = q11EdgeS001G024082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1695232128299 : Int) * 1099511627776 = (1695232128299 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G024082F01AtanPositive.hi) = q11EdgeS001G024082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G024082F01 : EV := ⟨⟨((1741662826219 : Rat) / 1099511627776), ((108853926639 : Rat) / 68719476736)⟩, ⟨((374228364875 : Rat) / 274877906944), ((1496913459501 : Rat) / 1099511627776)⟩, ⟨((1695232128297 : Rat) / 1099511627776), ((1695232128299 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G024082F01AtU_exact : edge q11EdgeS001G024082F01U q11EdgeS001G024082Y = q11EdgeS001G024082F01 := by
  refine q11Edge082_exact q11EdgeS001G024082F01U q11EdgeS001G024082Y q11EdgeS001G024082F01LogArgument q11EdgeS001G024082F01AtanArgument q11EdgeS001G024082F01LogValue q11EdgeS001G024082F01AtanValue q11EdgeS001G024082F01
    q11EdgeS001G024082F01LogArgument_exact q11EdgeS001G024082F01AtanArgument_exact q11EdgeS001G024082F01LogValue_exact q11EdgeS001G024082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F01U = N3.frac (4887136068378851368429) (1253064208311491605000) := rfl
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
  have hInt18 : (0 : Int) * 1253064208311491605000 ≤ (4887136068378851368429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4887136068378851368429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G024082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250612841662298321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250612841662298320 rfl
  have hInt22 : (0 : Int) * 250612841662298321 ≤ (28345206655000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28345206655000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G024082F01LogValue.lo = N3.frac (374228364875) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G024082F01LogValue.hi = N3.frac (1496913459501) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (374228364875 : Int) * (274877906944 : Int) = (374228364875 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F01LogValue.lo) = N3.frac (374228364875) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1496913459501 : Int) * (1099511627776 : Int) = (1496913459501 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F01LogValue.hi) = N3.frac (1496913459501) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G024082F01AtanValue.lo = N3.frac (1695232128297) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G024082F01AtanValue.hi = N3.frac (1695232128299) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((374228364875 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (99350457931 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F01LogValue.lo) - (1 : Rat)) = N3.frac (99350457931) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344439666847103220765027205120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4887136068378851368429 : Int) * (99350457931 : Int) * (344439666847103220765027205120000 : Int) = (485539206364545812249207146060399 : Int) * 1253064208311491605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F01LogValue.lo) - (1 : Rat))) = N3.frac (485539206364545812249207146060399) (344439666847103220765027205120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4305495835588790259562840064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28345206655000000 : Int) * (1695232128297 : Int) * (4305495835588790259562840064 : Int) = (750807890699592784633359375 : Int) * 250612841662298321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G024082Y * q11EdgeS001G024082F01AtanValue.lo) = N3.frac (750807890699592784633359375) (4305495835588790259562840064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344439666847103220765027205120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4305495835588790259562840064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344439666847103220765027205120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((485539206364545812249207146060399 : Int) * 4305495835588790259562840064 + (750807890699592784633359375 : Int) * 344439666847103220765027205120000) * (344439666847103220765027205120000 : Int) = (545603837620513235019875896060399 : Int) * 344439666847103220765027205120000 * 4305495835588790259562840064 := rfl
  have hBridge57 : ((q11EdgeS001G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F01AtanValue.lo)) = N3.frac (545603837620513235019875896060399) (344439666847103220765027205120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1496913459501 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (397401831725 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F01LogValue.hi) - (1 : Rat)) = N3.frac (397401831725) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55110346695536515322404352819200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4887136068378851368429 : Int) * (397401831725 : Int) * (55110346695536515322404352819200 : Int) = (77686273018522815402608297424401 : Int) * 1253064208311491605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F01LogValue.hi) - (1 : Rat))) = N3.frac (77686273018522815402608297424401) (55110346695536515322404352819200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4305495835588790259562840064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28345206655000000 : Int) * (1695232128299 : Int) * (4305495835588790259562840064 : Int) = (750807890700478572341328125 : Int) * 250612841662298321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G024082Y * q11EdgeS001G024082F01AtanValue.hi) = N3.frac (750807890700478572341328125) (4305495835588790259562840064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55110346695536515322404352819200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4305495835588790259562840064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55110346695536515322404352819200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((77686273018522815402608297424401 : Int) * 4305495835588790259562840064 + (750807890700478572341328125 : Int) * 55110346695536515322404352819200) * (55110346695536515322404352819200 : Int) = (87296614019488941128577297424401 : Int) * 55110346695536515322404352819200 * 4305495835588790259562840064 := rfl
  have hBridge77 : ((q11EdgeS001G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F01AtanValue.hi)) = N3.frac (87296614019488941128577297424401) (55110346695536515322404352819200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344439666847103220765027205120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1741662826219 : Int) * 344439666847103220765027205120000 ≤ (545603837620513235019875896060399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106301174420624807154063060762624 rfl
  have hInt80 : (545603837620513235019875896060399 : Int) * 1099511627776 < ((1741662826219 : Int)+1) * 344439666847103220765027205120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238138492426478413610964144357375 rfl
  have hBridge81 : (rdn ((q11EdgeS001G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F01AtanValue.lo))) = N3.frac (1741662826219) 1099511627776 := root129_rdn_cert (1741662826219 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55110346695536515322404352819200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1741662826224 : Int)-1) * 55110346695536515322404352819200 < (87296614019488941128577297424401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23971672196949639456926073880575 rfl
  have hInt84 : (87296614019488941128577297424401 : Int) * 1099511627776 ≤ (1741662826224 : Int) * 55110346695536515322404352819200 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31138674498586875865478278938624 rfl
  have hBridge85 : (rup ((q11EdgeS001G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F01AtanValue.hi))) = N3.frac (1741662826224) 1099511627776 := root129_rup_cert (1741662826224 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G024082F01.g.lo = N3.frac (1741662826219) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1741662826219 : Int) * 1099511627776 = (1741662826219 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F01AtanValue.lo))) = q11EdgeS001G024082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G024082F01.g.hi = N3.frac (108853926639) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1741662826224 : Int) * 68719476736 = (108853926639 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F01AtanValue.hi))) = q11EdgeS001G024082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G024082F01.l.lo = N3.frac (374228364875) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (374228364875 : Int) * 274877906944 = (374228364875 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F01LogValue.lo) = q11EdgeS001G024082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G024082F01.l.hi = N3.frac (1496913459501) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1496913459501 : Int) * 1099511627776 = (1496913459501 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F01LogValue.hi) = q11EdgeS001G024082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G024082F01.a.lo = N3.frac (1695232128297) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1695232128297 : Int) * 1099511627776 = (1695232128297 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G024082F01AtanValue.lo = q11EdgeS001G024082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G024082F01.a.hi = N3.frac (1695232128299) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1695232128299 : Int) * 1099511627776 = (1695232128299 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G024082F01AtanValue.hi = q11EdgeS001G024082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G024082F01_exact : edge (q11EdgeS001G024082X + frequencyEdge 1) q11EdgeS001G024082Y = q11EdgeS001G024082F01 := by
  rw [q11EdgeS001G024082F01U_exact]
  exact q11EdgeS001G024082F01AtU_exact

end Li2Lean.P0.Q11Data
end
