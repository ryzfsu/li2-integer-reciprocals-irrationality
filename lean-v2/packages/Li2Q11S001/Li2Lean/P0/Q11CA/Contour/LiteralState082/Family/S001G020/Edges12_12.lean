/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G020.Coordinates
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
def q11EdgeS001G020082F03U : Rat := ((29568116297351797470741 : Rat) / 5010781627963400045000)
def q11EdgeS001G020082F03LogArgument : Rat := ((874556201049735300144766946992573764751089081 : Rat) / 25107932523135541619802086076706002025000000)
def q11EdgeS001G020082F03AtanArgument : Rat := ((9856038765783932490247 : Rat) / 177231698950000000000)
theorem q11EdgeS001G020082F03U_exact : q11EdgeS001G020082X + frequencyEdge 3 = q11EdgeS001G020082F03U := by
  have hBridge1 : q11EdgeS001G020082X = N3.frac (12030380599479897313241) (5010781627963400045000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030380599479897313241 : Int) * 2 + (7 : Int) * 5010781627963400045000) * (5010781627963400045000 : Int) = (29568116297351797470741 : Int) * 5010781627963400045000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G020082X + frequencyEdge 3) = N3.frac (29568116297351797470741) (5010781627963400045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G020082F03U = N3.frac (29568116297351797470741) (5010781627963400045000) := rfl
  have hInt9 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29568116297351797470741 : Int) * 5010781627963400045000 = (29568116297351797470741 : Int) * 5010781627963400045000 := rfl
  have hBridge12 : (q11EdgeS001G020082X + frequencyEdge 3) = q11EdgeS001G020082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G020082F03LogArgument_exact : q11EdgeS001G020082F03U ^ 2 + q11EdgeS001G020082Y ^ 2 = q11EdgeS001G020082F03LogArgument := by
  have hBridge1 : q11EdgeS001G020082F03U = N3.frac (29568116297351797470741) (5010781627963400045000) := rfl
  have hInt2 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29568116297351797470741 : Int) * (29568116297351797470741 : Int) * (25107932523135541619802086076706002025000000 : Int) = (874273501373720969264844446992573764751089081 : Int) * 5010781627963400045000 * 5010781627963400045000 := rfl
  have hBridge6 : (q11EdgeS001G020082F03U * q11EdgeS001G020082F03U) = N3.frac (874273501373720969264844446992573764751089081) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F03U ^ 2) = (q11EdgeS001G020082F03U * q11EdgeS001G020082F03U) := pow_two q11EdgeS001G020082F03U
  have hBridge8 : (q11EdgeS001G020082F03U ^ 2) = N3.frac (874273501373720969264844446992573764751089081) (25107932523135541619802086076706002025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt10 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1004317300925421664792083443068240081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (106339019370000000 : Int) * (106339019370000000 : Int) * (1004317300925421664792083443068240081 : Int) = (11307987040573235196900000000000000 : Int) * 1002156325592680009 * 1002156325592680009 := rfl
  have hBridge14 : (q11EdgeS001G020082Y * q11EdgeS001G020082Y) = N3.frac (11307987040573235196900000000000000) (1004317300925421664792083443068240081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G020082Y ^ 2) = (q11EdgeS001G020082Y * q11EdgeS001G020082Y) := pow_two q11EdgeS001G020082Y
  have hBridge16 : (q11EdgeS001G020082Y ^ 2) = N3.frac (11307987040573235196900000000000000) (1004317300925421664792083443068240081) := hBridge15.trans hBridge14
  have hInt17 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1004317300925421664792083443068240081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((874273501373720969264844446992573764751089081 : Int) * 1004317300925421664792083443068240081 + (11307987040573235196900000000000000 : Int) * 25107932523135541619802086076706002025000000) * (25107932523135541619802086076706002025000000 : Int) = (874556201049735300144766946992573764751089081 : Int) * 25107932523135541619802086076706002025000000 * 1004317300925421664792083443068240081 := rfl
  have hBridge21 : ((q11EdgeS001G020082F03U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = N3.frac (874556201049735300144766946992573764751089081) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G020082F03LogArgument = N3.frac (874556201049735300144766946992573764751089081) (25107932523135541619802086076706002025000000) := rfl
  have hInt23 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (874556201049735300144766946992573764751089081 : Int) * 25107932523135541619802086076706002025000000 = (874556201049735300144766946992573764751089081 : Int) * 25107932523135541619802086076706002025000000 := rfl
  have hBridge26 : ((q11EdgeS001G020082F03U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = q11EdgeS001G020082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G020082F03AtanArgument_exact : q11EdgeS001G020082F03U / q11EdgeS001G020082Y = q11EdgeS001G020082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G020082F03U = N3.frac (29568116297351797470741) (5010781627963400045000) := rfl
  have hBridge2 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177231698950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (106339019370000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29568116297351797470741 : Int) * 1002156325592680009 * (177231698950000000000 : Int) = (9856038765783932490247 : Int) * 5010781627963400045000 * (106339019370000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G020082F03U / q11EdgeS001G020082Y) = N3.frac (9856038765783932490247) (177231698950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G020082F03AtanArgument = N3.frac (9856038765783932490247) (177231698950000000000) := rfl
  have hInt10 : (177231698950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (177231698950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9856038765783932490247 : Int) * 177231698950000000000 = (9856038765783932490247 : Int) * 177231698950000000000 := rfl
  have hBridge13 : (q11EdgeS001G020082F03U / q11EdgeS001G020082Y) = q11EdgeS001G020082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G020082F03LogK : Int := 5
def q11EdgeS001G020082F03LogDown : Rat := ((1196813884555 : Rat) / 1099511627776)
def q11EdgeS001G020082F03LogUp : Rat := ((299203471139 : Rat) / 274877906944)
def q11EdgeS001G020082F03LogY : Rat := ((97302256779 : Rat) / 2296325512331)
theorem q11EdgeS001G020082F03LogK_exact : logRed q11EdgeS001G020082F03LogArgument = q11EdgeS001G020082F03LogK := by
  have hBridge1 : q11EdgeS001G020082F03LogArgument = N3.frac (874556201049735300144766946992573764751089081) (25107932523135541619802086076706002025000000) := rfl
  have hInt2 : (25107932523135541619802086076706002025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6057422604925341546684878063584828519994679 : Int) * 874556201049735300144766946992573764751089081 + (210991346923323903108835744884929445229762543 : Int) * 25107932523135541619802086076706002025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G020082F03LogArgument.num = (874556201049735300144766946992573764751089081 : Int) ∧ q11EdgeS001G020082F03LogArgument.den = (25107932523135541619802086076706002025000000 : Nat) := N3.canonical hInt2 (-6057422604925341546684878063584828519994679) (210991346923323903108835744884929445229762543) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 874556201049735300144766946992573764751089081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (874556201049735300144766946992573764751089081 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 874556201049735300144766946992573764751089081 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25107932523135541619802086076706002025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25107932523135541619802086076706002025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25107932523135541619802086076706002025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (803453840740337331833666754454592064800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (874556201049735300144766946992573764751089081 : Int) * 1 * (803453840740337331833666754454592064800000000 : Int) = (874556201049735300144766946992573764751089081 : Int) * 25107932523135541619802086076706002025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G020082F03LogArgument / pow2z (5 : Int)) = N3.frac (874556201049735300144766946992573764751089081) (803453840740337331833666754454592064800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (803453840740337331833666754454592064800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 803453840740337331833666754454592064799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (874556201049735300144766946992573764751089081 : Int) * 3 ≤ (4 : Int) * 803453840740337331833666754454592064800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 590146759812143426900366176840646964946732757 rfl
  have hBridge42 : (q11EdgeS001G020082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (803453840740337331833666754454592064800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 803453840740337331833666754454592064799999999 rfl
  have hInt45 : (2 : Int) * 803453840740337331833666754454592064800000000 ≤ (874556201049735300144766946992573764751089081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016760921668531236766967332068537164653267243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G020082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G020082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G020082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 874556201049735300144766946992573764751089081 : Int) - (Nat.log2 25107932523135541619802086076706002025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G020082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G020082F03LogDown_exact : rdn (q11EdgeS001G020082F03LogArgument / pow2z q11EdgeS001G020082F03LogK) = q11EdgeS001G020082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G020082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G020082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F03LogArgument = N3.frac (874556201049735300144766946992573764751089081) (25107932523135541619802086076706002025000000) := rfl
  have hInt10 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (803453840740337331833666754454592064800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (874556201049735300144766946992573764751089081 : Int) * 1 * (803453840740337331833666754454592064800000000 : Int) = (874556201049735300144766946992573764751089081 : Int) * 25107932523135541619802086076706002025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F03LogArgument / pow2z q11EdgeS001G020082F03LogK) = N3.frac (874556201049735300144766946992573764751089081) (803453840740337331833666754454592064800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (803453840740337331833666754454592064800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1196813884555 : Int) * 803453840740337331833666754454592064800000000 ≤ (874556201049735300144766946992573764751089081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 711740603165864807807008434056167755089913856 rfl
  have hInt18 : (874556201049735300144766946992573764751089081 : Int) * 1099511627776 < ((1196813884555 : Int)+1) * 803453840740337331833666754454592064800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91713237574472524026658320398424309710086143 rfl
  have hBridge19 : (rdn (q11EdgeS001G020082F03LogArgument / pow2z q11EdgeS001G020082F03LogK)) = N3.frac (1196813884555) 1099511627776 := root129_rdn_cert (1196813884555 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082F03LogDown = N3.frac (1196813884555) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196813884555 : Int) * 1099511627776 = (1196813884555 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G020082F03LogArgument / pow2z q11EdgeS001G020082F03LogK)) = q11EdgeS001G020082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082F03LogUp_exact : rup (q11EdgeS001G020082F03LogArgument / pow2z q11EdgeS001G020082F03LogK) = q11EdgeS001G020082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G020082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G020082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F03LogArgument = N3.frac (874556201049735300144766946992573764751089081) (25107932523135541619802086076706002025000000) := rfl
  have hInt10 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (803453840740337331833666754454592064800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (874556201049735300144766946992573764751089081 : Int) * 1 * (803453840740337331833666754454592064800000000 : Int) = (874556201049735300144766946992573764751089081 : Int) * 25107932523135541619802086076706002025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F03LogArgument / pow2z q11EdgeS001G020082F03LogK) = N3.frac (874556201049735300144766946992573764751089081) (803453840740337331833666754454592064800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (803453840740337331833666754454592064800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1196813884556 : Int)-1) * 803453840740337331833666754454592064800000000 < (874556201049735300144766946992573764751089081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 711740603165864807807008434056167755089913855 rfl
  have hInt18 : (874556201049735300144766946992573764751089081 : Int) * 1099511627776 ≤ (1196813884556 : Int) * 803453840740337331833666754454592064800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91713237574472524026658320398424309710086144 rfl
  have hBridge19 : (rup (q11EdgeS001G020082F03LogArgument / pow2z q11EdgeS001G020082F03LogK)) = N3.frac (1196813884556) 1099511627776 := root129_rup_cert (1196813884556 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082F03LogUp = N3.frac (299203471139) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196813884556 : Int) * 274877906944 = (299203471139 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G020082F03LogArgument / pow2z q11EdgeS001G020082F03LogK)) = q11EdgeS001G020082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082F03LogY_exact : logCoordinate q11EdgeS001G020082F03LogDown = q11EdgeS001G020082F03LogY := by
  have hBridge1 : q11EdgeS001G020082F03LogDown = N3.frac (1196813884555) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1196813884555 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (97302256779 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G020082F03LogDown - (1 : Rat)) = N3.frac (97302256779) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1196813884555 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2296325512331 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G020082F03LogDown + (1 : Rat)) = N3.frac (2296325512331) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97302256779 : Int) * 1099511627776 * (2296325512331 : Int) = (97302256779 : Int) * 1099511627776 * (2296325512331 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G020082F03LogDown - (1 : Rat)) / (q11EdgeS001G020082F03LogDown + (1 : Rat))) = N3.frac (97302256779) (2296325512331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G020082F03LogDown = ((q11EdgeS001G020082F03LogDown - (1 : Rat)) / (q11EdgeS001G020082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G020082F03LogDown = N3.frac (97302256779) (2296325512331) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G020082F03LogY = N3.frac (97302256779) (2296325512331) := rfl
  have hInt23 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97302256779 : Int) * 2296325512331 = (97302256779 : Int) * 2296325512331 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G020082F03LogDown = q11EdgeS001G020082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G020082F03LogH0 : Rat := ((224366142960552809352270339880453494687940011107200472287947344471879138464257301874332662748121302660843338300614389430697076 : Rat) / 224231797475696386353327752616719852689473753037185794667679053261532248262230720796098654706792928710927361543349696201009055)
def q11EdgeS001G020082F03LogH1 : Rat := ((42569495509428151594404561359788988303198394921452592510138003868838848434706045386773489649874389943 : Rat) / 127570879973487864879001477015684799996734103300989882634265804501474558816031432520870698107091173765)
def q11EdgeS001G020082F03LogH2 : Rat := ((1614919155180991294224658128871916190586403250911236647023417648341901629856 : Rat) / 8064239079787244884947150170793016335119880431866871591945617711401875861455)
def q11EdgeS001G020082F03LogH3 : Rat := ((306290437714996978200634049791484096949583710255751 : Rat) / 2141038755771132060239331917130099742464680298115517)
def q11EdgeS001G020082F03LogH4 : Rat := ((58089429006973104026682740 : Rat) / 522037974999640733672302539)
def q11EdgeS001G020082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082F03LogP1 : Rat := ((9467729174286451454841 : Rat) / 5273110858582229633053561)
def q11EdgeS001G020082F03LogP2 : Rat := ((89637895717634811867947812898648525462335281 : Rat) / 27805698126897818964147167754936360291749094780721)
def q11EdgeS001G020082F03LogP3 : Rat := ((848667320407497680237373279289149133473715513494593267391772545321 : Rat) / 146622528723404452453584548559873024274906916943034028944465776570943197481)
def q11EdgeS001G020082F03LogP4 : Rat := ((8034952348685573344127443040922255422698672112877711669823345424339805865974962057348961 : Rat) / 773156848324168878054554406155665454525661232127211409904641239402876114036554136490125443073279841)
def q11EdgeS001G020082F03LogP5 : Rat := ((76072752765651847092971226451056429134149460938359567911839398779245210421055300106161852900495598354069770201 : Rat) / 4076941772285388842787777320303997321626795509767014448503255513846040877495104014474520994668962340198679300788176294563801)
def q11EdgeS001G020082F03LogP6 : Rat := ((720236220727642328552591448946707921635907586409343827861885135077198400611851638603426336765842620107375944721923634681294998993041 : Rat) / 21498165929245563693714740172845152135368049576354643451806748030566306409439370487749065986421707744390920417066142865168563383603955261828164745361)
theorem q11EdgeS001G020082F03LogH6_exact : hsum (q11EdgeS001G020082F03LogY ^ 2) 6 0 = q11EdgeS001G020082F03LogH6 := by
  have hBridge1 : q11EdgeS001G020082F03LogY = N3.frac (97302256779) (2296325512331) := rfl
  have hInt2 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97302256779 : Int) * (97302256779 : Int) * (5273110858582229633053561 : Int) = (9467729174286451454841 : Int) * 2296325512331 * 2296325512331 := rfl
  have hBridge6 : (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) = N3.frac (9467729174286451454841) (5273110858582229633053561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F03LogY ^ 2) = (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) := pow_two q11EdgeS001G020082F03LogY
  have hBridge8 : (q11EdgeS001G020082F03LogY ^ 2) = N3.frac (9467729174286451454841) (5273110858582229633053561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G020082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G020082F03LogH5_exact : hsum (q11EdgeS001G020082F03LogY ^ 2) 5 1 = q11EdgeS001G020082F03LogH5 := by
  have hBridge1 : q11EdgeS001G020082F03LogY = N3.frac (97302256779) (2296325512331) := rfl
  have hInt2 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97302256779 : Int) * (97302256779 : Int) * (5273110858582229633053561 : Int) = (9467729174286451454841 : Int) * 2296325512331 * 2296325512331 := rfl
  have hBridge6 : (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) = N3.frac (9467729174286451454841) (5273110858582229633053561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F03LogY ^ 2) = (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) := pow_two q11EdgeS001G020082F03LogY
  have hBridge8 : (q11EdgeS001G020082F03LogY ^ 2) = N3.frac (9467729174286451454841) (5273110858582229633053561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9467729174286451454841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5273110858582229633053561 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G020082F03LogY ^ 2) * q11EdgeS001G020082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082F03LogY ^ 2) * q11EdgeS001G020082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082F03LogY ^ 2) * q11EdgeS001G020082F03LogH6)) = q11EdgeS001G020082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F03LogY ^ 2) 5 0 q11EdgeS001G020082F03LogH6 q11EdgeS001G020082F03LogH5 q11EdgeS001G020082F03LogH6_exact hBridge32
theorem q11EdgeS001G020082F03LogH4_exact : hsum (q11EdgeS001G020082F03LogY ^ 2) 4 2 = q11EdgeS001G020082F03LogH4 := by
  have hBridge1 : q11EdgeS001G020082F03LogY = N3.frac (97302256779) (2296325512331) := rfl
  have hInt2 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97302256779 : Int) * (97302256779 : Int) * (5273110858582229633053561 : Int) = (9467729174286451454841 : Int) * 2296325512331 * 2296325512331 := rfl
  have hBridge6 : (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) = N3.frac (9467729174286451454841) (5273110858582229633053561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F03LogY ^ 2) = (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) := pow_two q11EdgeS001G020082F03LogY
  have hBridge8 : (q11EdgeS001G020082F03LogY ^ 2) = N3.frac (9467729174286451454841) (5273110858582229633053561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F03LogH4 = N3.frac (58089429006973104026682740) (522037974999640733672302539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58004219444404525963589171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9467729174286451454841 : Int) * (1 : Int) * (58004219444404525963589171 : Int) = (9467729174286451454841 : Int) * 5273110858582229633053561 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G020082F03LogY ^ 2) * q11EdgeS001G020082F03LogH5) = N3.frac (9467729174286451454841) (58004219444404525963589171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58004219444404525963589171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (522037974999640733672302539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58004219444404525963589171 + (9467729174286451454841 : Int) * 9) * (522037974999640733672302539 : Int) = (58089429006973104026682740 : Int) * 9 * 58004219444404525963589171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082F03LogY ^ 2) * q11EdgeS001G020082F03LogH5)) = N3.frac (58089429006973104026682740) (522037974999640733672302539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (522037974999640733672302539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (522037974999640733672302539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58089429006973104026682740 : Int) * 522037974999640733672302539 = (58089429006973104026682740 : Int) * 522037974999640733672302539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082F03LogY ^ 2) * q11EdgeS001G020082F03LogH5)) = q11EdgeS001G020082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F03LogY ^ 2) 4 1 q11EdgeS001G020082F03LogH5 q11EdgeS001G020082F03LogH4 q11EdgeS001G020082F03LogH5_exact hBridge32
theorem q11EdgeS001G020082F03LogH3_exact : hsum (q11EdgeS001G020082F03LogY ^ 2) 3 3 = q11EdgeS001G020082F03LogH3 := by
  have hBridge1 : q11EdgeS001G020082F03LogY = N3.frac (97302256779) (2296325512331) := rfl
  have hInt2 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97302256779 : Int) * (97302256779 : Int) * (5273110858582229633053561 : Int) = (9467729174286451454841 : Int) * 2296325512331 * 2296325512331 := rfl
  have hBridge6 : (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) = N3.frac (9467729174286451454841) (5273110858582229633053561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F03LogY ^ 2) = (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) := pow_two q11EdgeS001G020082F03LogY
  have hBridge8 : (q11EdgeS001G020082F03LogY ^ 2) = N3.frac (9467729174286451454841) (5273110858582229633053561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F03LogH3 = N3.frac (306290437714996978200634049791484096949583710255751) (2141038755771132060239331917130099742464680298115517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F03LogH4 = N3.frac (58089429006973104026682740) (522037974999640733672302539) := rfl
  have hInt19 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (522037974999640733672302539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (305862679395876008605618845304299963209240042587931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9467729174286451454841 : Int) * (58089429006973104026682740 : Int) * (305862679395876008605618845304299963209240042587931 : Int) = (61108331302995656430743498169161962906238238260 : Int) * 5273110858582229633053561 * 522037974999640733672302539 := rfl
  have hBridge23 : ((q11EdgeS001G020082F03LogY ^ 2) * q11EdgeS001G020082F03LogH4) = N3.frac (61108331302995656430743498169161962906238238260) (305862679395876008605618845304299963209240042587931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (305862679395876008605618845304299963209240042587931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2141038755771132060239331917130099742464680298115517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 305862679395876008605618845304299963209240042587931 + (61108331302995656430743498169161962906238238260 : Int) * 7) * (2141038755771132060239331917130099742464680298115517 : Int) = (306290437714996978200634049791484096949583710255751 : Int) * 7 * 305862679395876008605618845304299963209240042587931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082F03LogY ^ 2) * q11EdgeS001G020082F03LogH4)) = N3.frac (306290437714996978200634049791484096949583710255751) (2141038755771132060239331917130099742464680298115517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2141038755771132060239331917130099742464680298115517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2141038755771132060239331917130099742464680298115517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306290437714996978200634049791484096949583710255751 : Int) * 2141038755771132060239331917130099742464680298115517 = (306290437714996978200634049791484096949583710255751 : Int) * 2141038755771132060239331917130099742464680298115517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082F03LogY ^ 2) * q11EdgeS001G020082F03LogH4)) = q11EdgeS001G020082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F03LogY ^ 2) 3 2 q11EdgeS001G020082F03LogH4 q11EdgeS001G020082F03LogH3 q11EdgeS001G020082F03LogH4_exact hBridge32
theorem q11EdgeS001G020082F03LogH2_exact : hsum (q11EdgeS001G020082F03LogY ^ 2) 2 4 = q11EdgeS001G020082F03LogH2 := by
  have hBridge1 : q11EdgeS001G020082F03LogY = N3.frac (97302256779) (2296325512331) := rfl
  have hInt2 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97302256779 : Int) * (97302256779 : Int) * (5273110858582229633053561 : Int) = (9467729174286451454841 : Int) * 2296325512331 * 2296325512331 := rfl
  have hBridge6 : (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) = N3.frac (9467729174286451454841) (5273110858582229633053561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F03LogY ^ 2) = (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) := pow_two q11EdgeS001G020082F03LogY
  have hBridge8 : (q11EdgeS001G020082F03LogY ^ 2) = N3.frac (9467729174286451454841) (5273110858582229633053561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F03LogH2 = N3.frac (1614919155180991294224658128871916190586403250911236647023417648341901629856) (8064239079787244884947150170793016335119880431866871591945617711401875861455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F03LogH3 = N3.frac (306290437714996978200634049791484096949583710255751) (2141038755771132060239331917130099742464680298115517) := rfl
  have hInt19 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2141038755771132060239331917130099742464680298115517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1612847815957448976989430034158603267023976086373374318389123542280375172291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9467729174286451454841 : Int) * (306290437714996978200634049791484096949583710255751 : Int) * (1612847815957448976989430034158603267023976086373374318389123542280375172291 : Int) = (414267844708463447045618942662584712485432907572465726858821212305291513 : Int) * 5273110858582229633053561 * 2141038755771132060239331917130099742464680298115517 := rfl
  have hBridge23 : ((q11EdgeS001G020082F03LogY ^ 2) * q11EdgeS001G020082F03LogH3) = N3.frac (414267844708463447045618942662584712485432907572465726858821212305291513) (1612847815957448976989430034158603267023976086373374318389123542280375172291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1612847815957448976989430034158603267023976086373374318389123542280375172291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8064239079787244884947150170793016335119880431866871591945617711401875861455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1612847815957448976989430034158603267023976086373374318389123542280375172291 + (414267844708463447045618942662584712485432907572465726858821212305291513 : Int) * 5) * (8064239079787244884947150170793016335119880431866871591945617711401875861455 : Int) = (1614919155180991294224658128871916190586403250911236647023417648341901629856 : Int) * 5 * 1612847815957448976989430034158603267023976086373374318389123542280375172291 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082F03LogY ^ 2) * q11EdgeS001G020082F03LogH3)) = N3.frac (1614919155180991294224658128871916190586403250911236647023417648341901629856) (8064239079787244884947150170793016335119880431866871591945617711401875861455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8064239079787244884947150170793016335119880431866871591945617711401875861455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8064239079787244884947150170793016335119880431866871591945617711401875861455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1614919155180991294224658128871916190586403250911236647023417648341901629856 : Int) * 8064239079787244884947150170793016335119880431866871591945617711401875861455 = (1614919155180991294224658128871916190586403250911236647023417648341901629856 : Int) * 8064239079787244884947150170793016335119880431866871591945617711401875861455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082F03LogY ^ 2) * q11EdgeS001G020082F03LogH3)) = q11EdgeS001G020082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F03LogY ^ 2) 2 3 q11EdgeS001G020082F03LogH3 q11EdgeS001G020082F03LogH2 q11EdgeS001G020082F03LogH3_exact hBridge32
theorem q11EdgeS001G020082F03LogH1_exact : hsum (q11EdgeS001G020082F03LogY ^ 2) 1 5 = q11EdgeS001G020082F03LogH1 := by
  have hBridge1 : q11EdgeS001G020082F03LogY = N3.frac (97302256779) (2296325512331) := rfl
  have hInt2 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97302256779 : Int) * (97302256779 : Int) * (5273110858582229633053561 : Int) = (9467729174286451454841 : Int) * 2296325512331 * 2296325512331 := rfl
  have hBridge6 : (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) = N3.frac (9467729174286451454841) (5273110858582229633053561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F03LogY ^ 2) = (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) := pow_two q11EdgeS001G020082F03LogY
  have hBridge8 : (q11EdgeS001G020082F03LogY ^ 2) = N3.frac (9467729174286451454841) (5273110858582229633053561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F03LogH1 = N3.frac (42569495509428151594404561359788988303198394921452592510138003868838848434706045386773489649874389943) (127570879973487864879001477015684799996734103300989882634265804501474558816031432520870698107091173765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F03LogH2 = N3.frac (1614919155180991294224658128871916190586403250911236647023417648341901629856) (8064239079787244884947150170793016335119880431866871591945617711401875861455) := rfl
  have hInt19 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8064239079787244884947150170793016335119880431866871591945617711401875861455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42523626657829288293000492338561599998911367766996627544755268167158186272010477506956899369030391255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9467729174286451454841 : Int) * (1614919155180991294224658128871916190586403250911236647023417648341901629856 : Int) * (42523626657829288293000492338561599998911367766996627544755268167158186272010477506956899369030391255 : Int) = (15289617199621100468023007075796101429009051485321655127578567226887387565189293272196760281332896 : Int) * 5273110858582229633053561 * 8064239079787244884947150170793016335119880431866871591945617711401875861455 := rfl
  have hBridge23 : ((q11EdgeS001G020082F03LogY ^ 2) * q11EdgeS001G020082F03LogH2) = N3.frac (15289617199621100468023007075796101429009051485321655127578567226887387565189293272196760281332896) (42523626657829288293000492338561599998911367766996627544755268167158186272010477506956899369030391255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42523626657829288293000492338561599998911367766996627544755268167158186272010477506956899369030391255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (127570879973487864879001477015684799996734103300989882634265804501474558816031432520870698107091173765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42523626657829288293000492338561599998911367766996627544755268167158186272010477506956899369030391255 + (15289617199621100468023007075796101429009051485321655127578567226887387565189293272196760281332896 : Int) * 3) * (127570879973487864879001477015684799996734103300989882634265804501474558816031432520870698107091173765 : Int) = (42569495509428151594404561359788988303198394921452592510138003868838848434706045386773489649874389943 : Int) * 3 * 42523626657829288293000492338561599998911367766996627544755268167158186272010477506956899369030391255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082F03LogY ^ 2) * q11EdgeS001G020082F03LogH2)) = N3.frac (42569495509428151594404561359788988303198394921452592510138003868838848434706045386773489649874389943) (127570879973487864879001477015684799996734103300989882634265804501474558816031432520870698107091173765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (127570879973487864879001477015684799996734103300989882634265804501474558816031432520870698107091173765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (127570879973487864879001477015684799996734103300989882634265804501474558816031432520870698107091173765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42569495509428151594404561359788988303198394921452592510138003868838848434706045386773489649874389943 : Int) * 127570879973487864879001477015684799996734103300989882634265804501474558816031432520870698107091173765 = (42569495509428151594404561359788988303198394921452592510138003868838848434706045386773489649874389943 : Int) * 127570879973487864879001477015684799996734103300989882634265804501474558816031432520870698107091173765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082F03LogY ^ 2) * q11EdgeS001G020082F03LogH2)) = q11EdgeS001G020082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F03LogY ^ 2) 1 4 q11EdgeS001G020082F03LogH2 q11EdgeS001G020082F03LogH1 q11EdgeS001G020082F03LogH2_exact hBridge32
theorem q11EdgeS001G020082F03LogH0_exact : hsum (q11EdgeS001G020082F03LogY ^ 2) 0 6 = q11EdgeS001G020082F03LogH0 := by
  have hBridge1 : q11EdgeS001G020082F03LogY = N3.frac (97302256779) (2296325512331) := rfl
  have hInt2 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97302256779 : Int) * (97302256779 : Int) * (5273110858582229633053561 : Int) = (9467729174286451454841 : Int) * 2296325512331 * 2296325512331 := rfl
  have hBridge6 : (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) = N3.frac (9467729174286451454841) (5273110858582229633053561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F03LogY ^ 2) = (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) := pow_two q11EdgeS001G020082F03LogY
  have hBridge8 : (q11EdgeS001G020082F03LogY ^ 2) = N3.frac (9467729174286451454841) (5273110858582229633053561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F03LogH0 = N3.frac (224366142960552809352270339880453494687940011107200472287947344471879138464257301874332662748121302660843338300614389430697076) (224231797475696386353327752616719852689473753037185794667679053261532248262230720796098654706792928710927361543349696201009055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F03LogH1 = N3.frac (42569495509428151594404561359788988303198394921452592510138003868838848434706045386773489649874389943) (127570879973487864879001477015684799996734103300989882634265804501474558816031432520870698107091173765) := rfl
  have hInt19 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (127570879973487864879001477015684799996734103300989882634265804501474558816031432520870698107091173765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (224231797475696386353327752616719852689473753037185794667679053261532248262230720796098654706792928710927361543349696201009055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9467729174286451454841 : Int) * (42569495509428151594404561359788988303198394921452592510138003868838848434706045386773489649874389943 : Int) * (224231797475696386353327752616719852689473753037185794667679053261532248262230720796098654706792928710927361543349696201009055 : Int) = (134345484856422998942587263733641998466258070014677620268291210346890202026581078234008041328373949915976757264693229688021 : Int) * 5273110858582229633053561 * 127570879973487864879001477015684799996734103300989882634265804501474558816031432520870698107091173765 := rfl
  have hBridge23 : ((q11EdgeS001G020082F03LogY ^ 2) * q11EdgeS001G020082F03LogH1) = N3.frac (134345484856422998942587263733641998466258070014677620268291210346890202026581078234008041328373949915976757264693229688021) (224231797475696386353327752616719852689473753037185794667679053261532248262230720796098654706792928710927361543349696201009055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (224231797475696386353327752616719852689473753037185794667679053261532248262230720796098654706792928710927361543349696201009055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (224231797475696386353327752616719852689473753037185794667679053261532248262230720796098654706792928710927361543349696201009055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 224231797475696386353327752616719852689473753037185794667679053261532248262230720796098654706792928710927361543349696201009055 + (134345484856422998942587263733641998466258070014677620268291210346890202026581078234008041328373949915976757264693229688021 : Int) * 1) * (224231797475696386353327752616719852689473753037185794667679053261532248262230720796098654706792928710927361543349696201009055 : Int) = (224366142960552809352270339880453494687940011107200472287947344471879138464257301874332662748121302660843338300614389430697076 : Int) * 1 * 224231797475696386353327752616719852689473753037185794667679053261532248262230720796098654706792928710927361543349696201009055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082F03LogY ^ 2) * q11EdgeS001G020082F03LogH1)) = N3.frac (224366142960552809352270339880453494687940011107200472287947344471879138464257301874332662748121302660843338300614389430697076) (224231797475696386353327752616719852689473753037185794667679053261532248262230720796098654706792928710927361543349696201009055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (224231797475696386353327752616719852689473753037185794667679053261532248262230720796098654706792928710927361543349696201009055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (224231797475696386353327752616719852689473753037185794667679053261532248262230720796098654706792928710927361543349696201009055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (224366142960552809352270339880453494687940011107200472287947344471879138464257301874332662748121302660843338300614389430697076 : Int) * 224231797475696386353327752616719852689473753037185794667679053261532248262230720796098654706792928710927361543349696201009055 = (224366142960552809352270339880453494687940011107200472287947344471879138464257301874332662748121302660843338300614389430697076 : Int) * 224231797475696386353327752616719852689473753037185794667679053261532248262230720796098654706792928710927361543349696201009055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082F03LogY ^ 2) * q11EdgeS001G020082F03LogH1)) = q11EdgeS001G020082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F03LogY ^ 2) 0 5 q11EdgeS001G020082F03LogH1 q11EdgeS001G020082F03LogH0 q11EdgeS001G020082F03LogH1_exact hBridge32
theorem q11EdgeS001G020082F03LogP0_exact : (q11EdgeS001G020082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G020082F03LogP0 := by
  have hBridge1 : q11EdgeS001G020082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G020082F03LogP1_exact : (q11EdgeS001G020082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G020082F03LogP1 := by
  have hBridge1 : q11EdgeS001G020082F03LogP1 = N3.frac (9467729174286451454841) (5273110858582229633053561) := rfl
  have hBridge2 : q11EdgeS001G020082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082F03LogY = N3.frac (97302256779) (2296325512331) := rfl
  have hInt4 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97302256779 : Int) * (97302256779 : Int) * (5273110858582229633053561 : Int) = (9467729174286451454841 : Int) * 2296325512331 * 2296325512331 := rfl
  have hBridge8 : (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) = N3.frac (9467729174286451454841) (5273110858582229633053561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F03LogY ^ 2) = (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) := pow_two q11EdgeS001G020082F03LogY
  have hBridge10 : (q11EdgeS001G020082F03LogY ^ 2) = N3.frac (9467729174286451454841) (5273110858582229633053561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9467729174286451454841 : Int) * (5273110858582229633053561 : Int) = (9467729174286451454841 : Int) * 1 * 5273110858582229633053561 := rfl
  have hBridge15 : (q11EdgeS001G020082F03LogP0 * (q11EdgeS001G020082F03LogY ^ 2)) = N3.frac (9467729174286451454841) (5273110858582229633053561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9467729174286451454841 : Int) * 5273110858582229633053561 = (9467729174286451454841 : Int) * 5273110858582229633053561 := rfl
  have hBridge19 : (q11EdgeS001G020082F03LogP0 * (q11EdgeS001G020082F03LogY ^ 2)) = q11EdgeS001G020082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F03LogY ^ 2) 0 q11EdgeS001G020082F03LogP0 q11EdgeS001G020082F03LogP1 q11EdgeS001G020082F03LogP0_exact hBridge19
theorem q11EdgeS001G020082F03LogP2_exact : (q11EdgeS001G020082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G020082F03LogP2 := by
  have hBridge1 : q11EdgeS001G020082F03LogP2 = N3.frac (89637895717634811867947812898648525462335281) (27805698126897818964147167754936360291749094780721) := rfl
  have hBridge2 : q11EdgeS001G020082F03LogP1 = N3.frac (9467729174286451454841) (5273110858582229633053561) := rfl
  have hBridge3 : q11EdgeS001G020082F03LogY = N3.frac (97302256779) (2296325512331) := rfl
  have hInt4 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97302256779 : Int) * (97302256779 : Int) * (5273110858582229633053561 : Int) = (9467729174286451454841 : Int) * 2296325512331 * 2296325512331 := rfl
  have hBridge8 : (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) = N3.frac (9467729174286451454841) (5273110858582229633053561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F03LogY ^ 2) = (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) := pow_two q11EdgeS001G020082F03LogY
  have hBridge10 : (q11EdgeS001G020082F03LogY ^ 2) = N3.frac (9467729174286451454841) (5273110858582229633053561) := hBridge9.trans hBridge8
  have hInt11 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27805698126897818964147167754936360291749094780721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9467729174286451454841 : Int) * (9467729174286451454841 : Int) * (27805698126897818964147167754936360291749094780721 : Int) = (89637895717634811867947812898648525462335281 : Int) * 5273110858582229633053561 * 5273110858582229633053561 := rfl
  have hBridge15 : (q11EdgeS001G020082F03LogP1 * (q11EdgeS001G020082F03LogY ^ 2)) = N3.frac (89637895717634811867947812898648525462335281) (27805698126897818964147167754936360291749094780721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27805698126897818964147167754936360291749094780721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27805698126897818964147167754936360291749094780721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89637895717634811867947812898648525462335281 : Int) * 27805698126897818964147167754936360291749094780721 = (89637895717634811867947812898648525462335281 : Int) * 27805698126897818964147167754936360291749094780721 := rfl
  have hBridge19 : (q11EdgeS001G020082F03LogP1 * (q11EdgeS001G020082F03LogY ^ 2)) = q11EdgeS001G020082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F03LogY ^ 2) 1 q11EdgeS001G020082F03LogP1 q11EdgeS001G020082F03LogP2 q11EdgeS001G020082F03LogP1_exact hBridge19
theorem q11EdgeS001G020082F03LogP3_exact : (q11EdgeS001G020082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G020082F03LogP3 := by
  have hBridge1 : q11EdgeS001G020082F03LogP3 = N3.frac (848667320407497680237373279289149133473715513494593267391772545321) (146622528723404452453584548559873024274906916943034028944465776570943197481) := rfl
  have hBridge2 : q11EdgeS001G020082F03LogP2 = N3.frac (89637895717634811867947812898648525462335281) (27805698126897818964147167754936360291749094780721) := rfl
  have hBridge3 : q11EdgeS001G020082F03LogY = N3.frac (97302256779) (2296325512331) := rfl
  have hInt4 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97302256779 : Int) * (97302256779 : Int) * (5273110858582229633053561 : Int) = (9467729174286451454841 : Int) * 2296325512331 * 2296325512331 := rfl
  have hBridge8 : (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) = N3.frac (9467729174286451454841) (5273110858582229633053561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F03LogY ^ 2) = (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) := pow_two q11EdgeS001G020082F03LogY
  have hBridge10 : (q11EdgeS001G020082F03LogY ^ 2) = N3.frac (9467729174286451454841) (5273110858582229633053561) := hBridge9.trans hBridge8
  have hInt11 : (27805698126897818964147167754936360291749094780721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146622528723404452453584548559873024274906916943034028944465776570943197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89637895717634811867947812898648525462335281 : Int) * (9467729174286451454841 : Int) * (146622528723404452453584548559873024274906916943034028944465776570943197481 : Int) = (848667320407497680237373279289149133473715513494593267391772545321 : Int) * 27805698126897818964147167754936360291749094780721 * 5273110858582229633053561 := rfl
  have hBridge15 : (q11EdgeS001G020082F03LogP2 * (q11EdgeS001G020082F03LogY ^ 2)) = N3.frac (848667320407497680237373279289149133473715513494593267391772545321) (146622528723404452453584548559873024274906916943034028944465776570943197481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146622528723404452453584548559873024274906916943034028944465776570943197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146622528723404452453584548559873024274906916943034028944465776570943197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (848667320407497680237373279289149133473715513494593267391772545321 : Int) * 146622528723404452453584548559873024274906916943034028944465776570943197481 = (848667320407497680237373279289149133473715513494593267391772545321 : Int) * 146622528723404452453584548559873024274906916943034028944465776570943197481 := rfl
  have hBridge19 : (q11EdgeS001G020082F03LogP2 * (q11EdgeS001G020082F03LogY ^ 2)) = q11EdgeS001G020082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F03LogY ^ 2) 2 q11EdgeS001G020082F03LogP2 q11EdgeS001G020082F03LogP3 q11EdgeS001G020082F03LogP2_exact hBridge19
theorem q11EdgeS001G020082F03LogP4_exact : (q11EdgeS001G020082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G020082F03LogP4 := by
  have hBridge1 : q11EdgeS001G020082F03LogP4 = N3.frac (8034952348685573344127443040922255422698672112877711669823345424339805865974962057348961) (773156848324168878054554406155665454525661232127211409904641239402876114036554136490125443073279841) := rfl
  have hBridge2 : q11EdgeS001G020082F03LogP3 = N3.frac (848667320407497680237373279289149133473715513494593267391772545321) (146622528723404452453584548559873024274906916943034028944465776570943197481) := rfl
  have hBridge3 : q11EdgeS001G020082F03LogY = N3.frac (97302256779) (2296325512331) := rfl
  have hInt4 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97302256779 : Int) * (97302256779 : Int) * (5273110858582229633053561 : Int) = (9467729174286451454841 : Int) * 2296325512331 * 2296325512331 := rfl
  have hBridge8 : (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) = N3.frac (9467729174286451454841) (5273110858582229633053561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F03LogY ^ 2) = (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) := pow_two q11EdgeS001G020082F03LogY
  have hBridge10 : (q11EdgeS001G020082F03LogY ^ 2) = N3.frac (9467729174286451454841) (5273110858582229633053561) := hBridge9.trans hBridge8
  have hInt11 : (146622528723404452453584548559873024274906916943034028944465776570943197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (773156848324168878054554406155665454525661232127211409904641239402876114036554136490125443073279841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (848667320407497680237373279289149133473715513494593267391772545321 : Int) * (9467729174286451454841 : Int) * (773156848324168878054554406155665454525661232127211409904641239402876114036554136490125443073279841 : Int) = (8034952348685573344127443040922255422698672112877711669823345424339805865974962057348961 : Int) * 146622528723404452453584548559873024274906916943034028944465776570943197481 * 5273110858582229633053561 := rfl
  have hBridge15 : (q11EdgeS001G020082F03LogP3 * (q11EdgeS001G020082F03LogY ^ 2)) = N3.frac (8034952348685573344127443040922255422698672112877711669823345424339805865974962057348961) (773156848324168878054554406155665454525661232127211409904641239402876114036554136490125443073279841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (773156848324168878054554406155665454525661232127211409904641239402876114036554136490125443073279841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (773156848324168878054554406155665454525661232127211409904641239402876114036554136490125443073279841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8034952348685573344127443040922255422698672112877711669823345424339805865974962057348961 : Int) * 773156848324168878054554406155665454525661232127211409904641239402876114036554136490125443073279841 = (8034952348685573344127443040922255422698672112877711669823345424339805865974962057348961 : Int) * 773156848324168878054554406155665454525661232127211409904641239402876114036554136490125443073279841 := rfl
  have hBridge19 : (q11EdgeS001G020082F03LogP3 * (q11EdgeS001G020082F03LogY ^ 2)) = q11EdgeS001G020082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F03LogY ^ 2) 3 q11EdgeS001G020082F03LogP3 q11EdgeS001G020082F03LogP4 q11EdgeS001G020082F03LogP3_exact hBridge19
theorem q11EdgeS001G020082F03LogP5_exact : (q11EdgeS001G020082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G020082F03LogP5 := by
  have hBridge1 : q11EdgeS001G020082F03LogP5 = N3.frac (76072752765651847092971226451056429134149460938359567911839398779245210421055300106161852900495598354069770201) (4076941772285388842787777320303997321626795509767014448503255513846040877495104014474520994668962340198679300788176294563801) := rfl
  have hBridge2 : q11EdgeS001G020082F03LogP4 = N3.frac (8034952348685573344127443040922255422698672112877711669823345424339805865974962057348961) (773156848324168878054554406155665454525661232127211409904641239402876114036554136490125443073279841) := rfl
  have hBridge3 : q11EdgeS001G020082F03LogY = N3.frac (97302256779) (2296325512331) := rfl
  have hInt4 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97302256779 : Int) * (97302256779 : Int) * (5273110858582229633053561 : Int) = (9467729174286451454841 : Int) * 2296325512331 * 2296325512331 := rfl
  have hBridge8 : (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) = N3.frac (9467729174286451454841) (5273110858582229633053561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F03LogY ^ 2) = (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) := pow_two q11EdgeS001G020082F03LogY
  have hBridge10 : (q11EdgeS001G020082F03LogY ^ 2) = N3.frac (9467729174286451454841) (5273110858582229633053561) := hBridge9.trans hBridge8
  have hInt11 : (773156848324168878054554406155665454525661232127211409904641239402876114036554136490125443073279841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4076941772285388842787777320303997321626795509767014448503255513846040877495104014474520994668962340198679300788176294563801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8034952348685573344127443040922255422698672112877711669823345424339805865974962057348961 : Int) * (9467729174286451454841 : Int) * (4076941772285388842787777320303997321626795509767014448503255513846040877495104014474520994668962340198679300788176294563801 : Int) = (76072752765651847092971226451056429134149460938359567911839398779245210421055300106161852900495598354069770201 : Int) * 773156848324168878054554406155665454525661232127211409904641239402876114036554136490125443073279841 * 5273110858582229633053561 := rfl
  have hBridge15 : (q11EdgeS001G020082F03LogP4 * (q11EdgeS001G020082F03LogY ^ 2)) = N3.frac (76072752765651847092971226451056429134149460938359567911839398779245210421055300106161852900495598354069770201) (4076941772285388842787777320303997321626795509767014448503255513846040877495104014474520994668962340198679300788176294563801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4076941772285388842787777320303997321626795509767014448503255513846040877495104014474520994668962340198679300788176294563801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4076941772285388842787777320303997321626795509767014448503255513846040877495104014474520994668962340198679300788176294563801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76072752765651847092971226451056429134149460938359567911839398779245210421055300106161852900495598354069770201 : Int) * 4076941772285388842787777320303997321626795509767014448503255513846040877495104014474520994668962340198679300788176294563801 = (76072752765651847092971226451056429134149460938359567911839398779245210421055300106161852900495598354069770201 : Int) * 4076941772285388842787777320303997321626795509767014448503255513846040877495104014474520994668962340198679300788176294563801 := rfl
  have hBridge19 : (q11EdgeS001G020082F03LogP4 * (q11EdgeS001G020082F03LogY ^ 2)) = q11EdgeS001G020082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F03LogY ^ 2) 4 q11EdgeS001G020082F03LogP4 q11EdgeS001G020082F03LogP5 q11EdgeS001G020082F03LogP4_exact hBridge19
theorem q11EdgeS001G020082F03LogP6_exact : (q11EdgeS001G020082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G020082F03LogP6 := by
  have hBridge1 : q11EdgeS001G020082F03LogP6 = N3.frac (720236220727642328552591448946707921635907586409343827861885135077198400611851638603426336765842620107375944721923634681294998993041) (21498165929245563693714740172845152135368049576354643451806748030566306409439370487749065986421707744390920417066142865168563383603955261828164745361) := rfl
  have hBridge2 : q11EdgeS001G020082F03LogP5 = N3.frac (76072752765651847092971226451056429134149460938359567911839398779245210421055300106161852900495598354069770201) (4076941772285388842787777320303997321626795509767014448503255513846040877495104014474520994668962340198679300788176294563801) := rfl
  have hBridge3 : q11EdgeS001G020082F03LogY = N3.frac (97302256779) (2296325512331) := rfl
  have hInt4 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97302256779 : Int) * (97302256779 : Int) * (5273110858582229633053561 : Int) = (9467729174286451454841 : Int) * 2296325512331 * 2296325512331 := rfl
  have hBridge8 : (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) = N3.frac (9467729174286451454841) (5273110858582229633053561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F03LogY ^ 2) = (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) := pow_two q11EdgeS001G020082F03LogY
  have hBridge10 : (q11EdgeS001G020082F03LogY ^ 2) = N3.frac (9467729174286451454841) (5273110858582229633053561) := hBridge9.trans hBridge8
  have hInt11 : (4076941772285388842787777320303997321626795509767014448503255513846040877495104014474520994668962340198679300788176294563801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21498165929245563693714740172845152135368049576354643451806748030566306409439370487749065986421707744390920417066142865168563383603955261828164745361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76072752765651847092971226451056429134149460938359567911839398779245210421055300106161852900495598354069770201 : Int) * (9467729174286451454841 : Int) * (21498165929245563693714740172845152135368049576354643451806748030566306409439370487749065986421707744390920417066142865168563383603955261828164745361 : Int) = (720236220727642328552591448946707921635907586409343827861885135077198400611851638603426336765842620107375944721923634681294998993041 : Int) * 4076941772285388842787777320303997321626795509767014448503255513846040877495104014474520994668962340198679300788176294563801 * 5273110858582229633053561 := rfl
  have hBridge15 : (q11EdgeS001G020082F03LogP5 * (q11EdgeS001G020082F03LogY ^ 2)) = N3.frac (720236220727642328552591448946707921635907586409343827861885135077198400611851638603426336765842620107375944721923634681294998993041) (21498165929245563693714740172845152135368049576354643451806748030566306409439370487749065986421707744390920417066142865168563383603955261828164745361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21498165929245563693714740172845152135368049576354643451806748030566306409439370487749065986421707744390920417066142865168563383603955261828164745361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21498165929245563693714740172845152135368049576354643451806748030566306409439370487749065986421707744390920417066142865168563383603955261828164745361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (720236220727642328552591448946707921635907586409343827861885135077198400611851638603426336765842620107375944721923634681294998993041 : Int) * 21498165929245563693714740172845152135368049576354643451806748030566306409439370487749065986421707744390920417066142865168563383603955261828164745361 = (720236220727642328552591448946707921635907586409343827861885135077198400611851638603426336765842620107375944721923634681294998993041 : Int) * 21498165929245563693714740172845152135368049576354643451806748030566306409439370487749065986421707744390920417066142865168563383603955261828164745361 := rfl
  have hBridge19 : (q11EdgeS001G020082F03LogP5 * (q11EdgeS001G020082F03LogY ^ 2)) = q11EdgeS001G020082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F03LogY ^ 2) 5 q11EdgeS001G020082F03LogP5 q11EdgeS001G020082F03LogP6 q11EdgeS001G020082F03LogP5_exact hBridge19
def q11EdgeS001G020082F03LogPositive : QI := ⟨((3903852016927 : Rat) / 1099511627776), ((3903852016929 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G020082F03LogPositive_exact : logPos q11EdgeS001G020082F03LogArgument q11EdgeS001G020082F03LogK = q11EdgeS001G020082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G020082F03LogArgument q11EdgeS001G020082F03LogK q11EdgeS001G020082F03LogDown q11EdgeS001G020082F03LogUp q11EdgeS001G020082F03LogY q11EdgeS001G020082F03LogH0 q11EdgeS001G020082F03LogP6 q11EdgeS001G020082F03LogPositive
    q11EdgeS001G020082F03LogDown_exact q11EdgeS001G020082F03LogUp_exact q11EdgeS001G020082F03LogY_exact q11EdgeS001G020082F03LogH0_exact q11EdgeS001G020082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F03LogDown = N3.frac (1196813884555) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G020082F03LogUp = N3.frac (299203471139) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G020082F03LogY = N3.frac (97302256779) (2296325512331) := rfl
  have hBridge7 : q11EdgeS001G020082F03LogH0 = N3.frac (224366142960552809352270339880453494687940011107200472287947344471879138464257301874332662748121302660843338300614389430697076) (224231797475696386353327752616719852689473753037185794667679053261532248262230720796098654706792928710927361543349696201009055) := rfl
  have hBridge8 : q11EdgeS001G020082F03LogP6 = N3.frac (720236220727642328552591448946707921635907586409343827861885135077198400611851638603426336765842620107375944721923634681294998993041) (21498165929245563693714740172845152135368049576354643451806748030566306409439370487749065986421707744390920417066142865168563383603955261828164745361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1196813884555 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196813884554 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G020082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2296325512331 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2296325512330 rfl
  have hInt15 : (0 : Int) * 2296325512331 ≤ (97302256779 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97302256779 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G020082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (224231797475696386353327752616719852689473753037185794667679053261532248262230720796098654706792928710927361543349696201009055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (514909197219279536913810668314350041603854664193893037234693469867465076524845244369028659455596136608048232894158557994675322582045157205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97302256779 : Int) * (224366142960552809352270339880453494687940011107200472287947344471879138464257301874332662748121302660843338300614389430697076 : Int) * (514909197219279536913810668314350041603854664193893037234693469867465076524845244369028659455596136608048232894158557994675322582045157205 : Int) = (21831332054861532723384441277673490103093851435300932450391926138633950075502459700502034739984506791345354452017946813847990513916478204 : Int) * 2296325512331 * 224231797475696386353327752616719852689473753037185794667679053261532248262230720796098654706792928710927361543349696201009055 := rfl
  have hBridge21 : (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogH0) = N3.frac (21831332054861532723384441277673490103093851435300932450391926138633950075502459700502034739984506791345354452017946813847990513916478204) (514909197219279536913810668314350041603854664193893037234693469867465076524845244369028659455596136608048232894158557994675322582045157205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (514909197219279536913810668314350041603854664193893037234693469867465076524845244369028659455596136608048232894158557994675322582045157205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (514909197219279536913810668314350041603854664193893037234693469867465076524845244369028659455596136608048232894158557994675322582045157205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (21831332054861532723384441277673490103093851435300932450391926138633950075502459700502034739984506791345354452017946813847990513916478204 : Int) * (514909197219279536913810668314350041603854664193893037234693469867465076524845244369028659455596136608048232894158557994675322582045157205 : Int) = (43662664109723065446768882555346980206187702870601864900783852277267900151004919401004069479969013582690708904035893627695981027832956408 : Int) * 1 * 514909197219279536913810668314350041603854664193893037234693469867465076524845244369028659455596136608048232894158557994675322582045157205 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogH0)) = N3.frac (43662664109723065446768882555346980206187702870601864900783852277267900151004919401004069479969013582690708904035893627695981027832956408) (514909197219279536913810668314350041603854664193893037234693469867465076524845244369028659455596136608048232894158557994675322582045157205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21498165929245563693714740172845152135368049576354643451806748030566306409439370487749065986421707744390920417066142865168563383603955261828164745361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49366786891651667745278393491975191471178675108670784127820964978893198813722191489762495310236553925558430718264058710772241566529599451815563656576570480546491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97302256779 : Int) * (720236220727642328552591448946707921635907586409343827861885135077198400611851638603426336765842620107375944721923634681294998993041 : Int) * (49366786891651667745278393491975191471178675108670784127820964978893198813722191489762495310236553925558430718264058710772241566529599451815563656576570480546491 : Int) = (70080609690777576076093736571292243277730489719516103743515921960284658764262498850042498369201347017990042725220323252588355820269421816074939 : Int) * 2296325512331 * 21498165929245563693714740172845152135368049576354643451806748030566306409439370487749065986421707744390920417066142865168563383603955261828164745361 := rfl
  have hBridge31 : (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogP6) = N3.frac (70080609690777576076093736571292243277730489719516103743515921960284658764262498850042498369201347017990042725220323252588355820269421816074939) (49366786891651667745278393491975191471178675108670784127820964978893198813722191489762495310236553925558430718264058710772241566529599451815563656576570480546491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2296325512331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (97302256779 : Int) * (97302256779 : Int) * (5273110858582229633053561 : Int) = (9467729174286451454841 : Int) * 2296325512331 * 2296325512331 := rfl
  have hBridge36 : (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) = N3.frac (9467729174286451454841) (5273110858582229633053561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G020082F03LogY ^ 2) = (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogY) := pow_two q11EdgeS001G020082F03LogY
  have hBridge38 : (q11EdgeS001G020082F03LogY ^ 2) = N3.frac (9467729174286451454841) (5273110858582229633053561) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5273110858582229633053561 - (9467729174286451454841 : Int) * 1) * (5273110858582229633053561 : Int) = (5263643129407943181598720 : Int) * 1 * 5273110858582229633053561 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G020082F03LogY ^ 2)) = N3.frac (5263643129407943181598720) (5273110858582229633053561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49366786891651667745278393491975191471178675108670784127820964978893198813722191489762495310236553925558430718264058710772241566529599451815563656576570480546491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5273110858582229633053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49278150149313097035541037688285099996253133279114797812424342436699836865605052623897565979729249436054634588770577150244787213817308627067558881766815375032320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5263643129407943181598720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (70080609690777576076093736571292243277730489719516103743515921960284658764262498850042498369201347017990042725220323252588355820269421816074939 : Int) * 5273110858582229633053561 * (49278150149313097035541037688285099996253133279114797812424342436699836865605052623897565979729249436054634588770577150244787213817308627067558881766815375032320 : Int) = (70080609690777576076093736571292243277730489719516103743515921960284658764262498850042498369201347017990042725220323252588355820269421816074939 : Int) * 49366786891651667745278393491975191471178675108670784127820964978893198813722191489762495310236553925558430718264058710772241566529599451815563656576570480546491 * (5263643129407943181598720 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogP6) / ((1 : Rat) - (q11EdgeS001G020082F03LogY ^ 2))) = N3.frac (70080609690777576076093736571292243277730489719516103743515921960284658764262498850042498369201347017990042725220323252588355820269421816074939) (49278150149313097035541037688285099996253133279114797812424342436699836865605052623897565979729249436054634588770577150244787213817308627067558881766815375032320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49278150149313097035541037688285099996253133279114797812424342436699836865605052623897565979729249436054634588770577150244787213817308627067558881766815375032320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24639075074656548517770518844142549998126566639557398906212171218349918432802526311948782989864624718027317294385288575122393606908654313533779440883407687516160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (70080609690777576076093736571292243277730489719516103743515921960284658764262498850042498369201347017990042725220323252588355820269421816074939 : Int) * (24639075074656548517770518844142549998126566639557398906212171218349918432802526311948782989864624718027317294385288575122393606908654313533779440883407687516160 : Int) = (70080609690777576076093736571292243277730489719516103743515921960284658764262498850042498369201347017990042725220323252588355820269421816074939 : Int) * 1 * 49278150149313097035541037688285099996253133279114797812424342436699836865605052623897565979729249436054634588770577150244787213817308627067558881766815375032320 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogP6) / ((1 : Rat) - (q11EdgeS001G020082F03LogY ^ 2)))) = N3.frac (70080609690777576076093736571292243277730489719516103743515921960284658764262498850042498369201347017990042725220323252588355820269421816074939) (24639075074656548517770518844142549998126566639557398906212171218349918432802526311948782989864624718027317294385288575122393606908654313533779440883407687516160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G020082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G020082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G020082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G020082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((299203471139 : Int) * 1099511627776 - (1196813884555 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G020082F03LogUp - q11EdgeS001G020082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1196813884555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1196813884555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1196813884555 : Int) = (1 : Int) * 1099511627776 * (1196813884555 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G020082F03LogUp - q11EdgeS001G020082F03LogDown) / q11EdgeS001G020082F03LogDown) = N3.frac (1) (1196813884555) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (514909197219279536913810668314350041603854664193893037234693469867465076524845244369028659455596136608048232894158557994675322582045157205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24639075074656548517770518844142549998126566639557398906212171218349918432802526311948782989864624718027317294385288575122393606908654313533779440883407687516160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (271029825821222033695475707285568049979392233035131387968333883401849102760827789431436612888510871898300490238238174326346329675995197448871573849717484562677760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((43662664109723065446768882555346980206187702870601864900783852277267900151004919401004069479969013582690708904035893627695981027832956408 : Int) * 24639075074656548517770518844142549998126566639557398906212171218349918432802526311948782989864624718027317294385288575122393606908654313533779440883407687516160 - (70080609690777576076093736571292243277730489719516103743515921960284658764262498850042498369201347017990042725220323252588355820269421816074939 : Int) * 514909197219279536913810668314350041603854664193893037234693469867465076524845244369028659455596136608048232894158557994675322582045157205) * (271029825821222033695475707285568049979392233035131387968333883401849102760827789431436612888510871898300490238238174326346329675995197448871573849717484562677760 : Int) = (22982468195279059393683194853112620406862100368458391311040817922146553638016376003121856629590650801413553430412158202557814228351603940619054393706160174035447 : Int) * 514909197219279536913810668314350041603854664193893037234693469867465076524845244369028659455596136608048232894158557994675322582045157205 * 24639075074656548517770518844142549998126566639557398906212171218349918432802526311948782989864624718027317294385288575122393606908654313533779440883407687516160 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogP6) / ((1 : Rat) - (q11EdgeS001G020082F03LogY ^ 2))))) = N3.frac (22982468195279059393683194853112620406862100368458391311040817922146553638016376003121856629590650801413553430412158202557814228351603940619054393706160174035447) (271029825821222033695475707285568049979392233035131387968333883401849102760827789431436612888510871898300490238238174326346329675995197448871573849717484562677760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G020082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (271029825821222033695475707285568049979392233035131387968333883401849102760827789431436612888510871898300490238238174326346329675995197448871573849717484562677760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5169483677315178560170663972579346656406254444792392501227071445500356726852947033528072603006570280042657665982020842101027101058868359544211842531537715200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((22982468195279059393683194853112620406862100368458391311040817922146553638016376003121856629590650801413553430412158202557814228351603940619054393706160174035447 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 271029825821222033695475707285568049979392233035131387968333883401849102760827789431436612888510871898300490238238174326346329675995197448871573849717484562677760) * (5169483677315178560170663972579346656406254444792392501227071445500356726852947033528072603006570280042657665982020842101027101058868359544211842531537715200000000000000000000 : Int) = (18354420972317593419010199739150106190844681495687098041764062712673874896165358381844902839525126660023747689895350313764570573048008603942847887778191825189259981555969167067 : Int) * 271029825821222033695475707285568049979392233035131387968333883401849102760827789431436612888510871898300490238238174326346329675995197448871573849717484562677760 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogP6) / ((1 : Rat) - (q11EdgeS001G020082F03LogY ^ 2))))) + ((q11EdgeS001G020082F03LogK : Rat) * L2.lo)) = N3.frac (18354420972317593419010199739150106190844681495687098041764062712673874896165358381844902839525126660023747689895350313764570573048008603942847887778191825189259981555969167067) (5169483677315178560170663972579346656406254444792392501227071445500356726852947033528072603006570280042657665982020842101027101058868359544211842531537715200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (514909197219279536913810668314350041603854664193893037234693469867465076524845244369028659455596136608048232894158557994675322582045157205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24639075074656548517770518844142549998126566639557398906212171218349918432802526311948782989864624718027317294385288575122393606908654313533779440883407687516160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (54205965164244406739095141457113609995878446607026277593666776680369820552165557886287322577702174379660098047647634865269265935199039489774314769943496912535552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((43662664109723065446768882555346980206187702870601864900783852277267900151004919401004069479969013582690708904035893627695981027832956408 : Int) * 24639075074656548517770518844142549998126566639557398906212171218349918432802526311948782989864624718027317294385288575122393606908654313533779440883407687516160 + (70080609690777576076093736571292243277730489719516103743515921960284658764262498850042498369201347017990042725220323252588355820269421816074939 : Int) * 514909197219279536913810668314350041603854664193893037234693469867465076524845244369028659455596136608048232894158557994675322582045157205) * (54205965164244406739095141457113609995878446607026277593666776680369820552165557886287322577702174379660098047647634865269265935199039489774314769943496912535552 : Int) = (4596493639055812187091321610043858816184860987377548684222318350300167199073331825876869888673125100469703510568358519667750836639743099512576487926688025536821 : Int) * 514909197219279536913810668314350041603854664193893037234693469867465076524845244369028659455596136608048232894158557994675322582045157205 * 24639075074656548517770518844142549998126566639557398906212171218349918432802526311948782989864624718027317294385288575122393606908654313533779440883407687516160 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogP6) / ((1 : Rat) - (q11EdgeS001G020082F03LogY ^ 2))))) = N3.frac (4596493639055812187091321610043858816184860987377548684222318350300167199073331825876869888673125100469703510568358519667750836639743099512576487926688025536821) (54205965164244406739095141457113609995878446607026277593666776680369820552165557886287322577702174379660098047647634865269265935199039489774314769943496912535552) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (54205965164244406739095141457113609995878446607026277593666776680369820552165557886287322577702174379660098047647634865269265935199039489774314769943496912535552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1196813884555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (271029825821222033695475707285568049979392233035131387968333883401849102760827789431436612888510871898300490238238174326346329675995197448871573849717484562677760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4596493639055812187091321610043858816184860987377548684222318350300167199073331825876869888673125100469703510568358519667750836639743099512576487926688025536821 : Int) * 1196813884555 + (1 : Int) * 54205965164244406739095141457113609995878446607026277593666776680369820552165557886287322577702174379660098047647634865269265935199039489774314769943496912535552) * (271029825821222033695475707285568049979392233035131387968333883401849102760827789431436612888510871898300490238238174326346329675995197448871573849717484562677760 : Int) = (22982468195505520395293169432796122659857659113009066446545174630000176153284408782693415443342698782107724625703541388679464832647742042472003384477283073494537 : Int) * 54205965164244406739095141457113609995878446607026277593666776680369820552165557886287322577702174379660098047647634865269265935199039489774314769943496912535552 * 1196813884555 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogP6) / ((1 : Rat) - (q11EdgeS001G020082F03LogY ^ 2))))) + ((q11EdgeS001G020082F03LogUp - q11EdgeS001G020082F03LogDown) / q11EdgeS001G020082F03LogDown)) = N3.frac (22982468195505520395293169432796122659857659113009066446545174630000176153284408782693415443342698782107724625703541388679464832647742042472003384477283073494537) (271029825821222033695475707285568049979392233035131387968333883401849102760827789431436612888510871898300490238238174326346329675995197448871573849717484562677760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G020082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (271029825821222033695475707285568049979392233035131387968333883401849102760827789431436612888510871898300490238238174326346329675995197448871573849717484562677760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5169483677315178560170663972579346656406254444792392501227071445500356726852947033528072603006570280042657665982020842101027101058868359544211842531537715200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((22982468195505520395293169432796122659857659113009066446545174630000176153284408782693415443342698782107724625703541388679464832647742042472003384477283073494537 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 271029825821222033695475707285568049979392233035131387968333883401849102760827789431436612888510871898300490238238174326346329675995197448871573849717484562677760) * (5169483677315178560170663972579346656406254444792392501227071445500356726852947033528072603006570280042657665982020842101027101058868359544211842531537715200000000000000000000 : Int) = (18354420972321912819854108501295904157257663240090527366589374714341456062530213236363427091988585425584877341150651551740895666422019242627782134588172196410868102841380761893 : Int) * 271029825821222033695475707285568049979392233035131387968333883401849102760827789431436612888510871898300490238238174326346329675995197448871573849717484562677760 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogP6) / ((1 : Rat) - (q11EdgeS001G020082F03LogY ^ 2))))) + ((q11EdgeS001G020082F03LogUp - q11EdgeS001G020082F03LogDown) / q11EdgeS001G020082F03LogDown)) + ((q11EdgeS001G020082F03LogK : Rat) * L2.hi)) = N3.frac (18354420972321912819854108501295904157257663240090527366589374714341456062530213236363427091988585425584877341150651551740895666422019242627782134588172196410868102841380761893) (5169483677315178560170663972579346656406254444792392501227071445500356726852947033528072603006570280042657665982020842101027101058868359544211842531537715200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5169483677315178560170663972579346656406254444792392501227071445500356726852947033528072603006570280042657665982020842101027101058868359544211842531537715200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3903852016927 : Int) * 5169483677315178560170663972579346656406254444792392501227071445500356726852947033528072603006570280042657665982020842101027101058868359544211842531537715200000000000000000000 ≤ (18354420972317593419010199739150106190844681495687098041764062712673874896165358381844902839525126660023747689895350313764570573048008603942847887778191825189259981555969167067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 805116985455559249167185543420579914847453760573438820901405689286876712226763132746172837980624391445950025589684442693951149598760868860638657530376403059396131104061652992 rfl
  have hInt114 : (18354420972317593419010199739150106190844681495687098041764062712673874896165358381844902839525126660023747689895350313764570573048008603942847887778191825189259981555969167067 : Int) * 1099511627776 < ((3903852016927 : Int)+1) * 5169483677315178560170663972579346656406254444792392501227071445500356726852947033528072603006570280042657665982020842101027101058868359544211842531537715200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4364366691859619311003478429158766741558800684218953680325665756213480014626183900781899765025945888596707640392336399407075951460107490683573185001161312140603868895938347007 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogP6) / ((1 : Rat) - (q11EdgeS001G020082F03LogY ^ 2))))) + ((q11EdgeS001G020082F03LogK : Rat) * L2.lo))) = N3.frac (3903852016927) 1099511627776 := root129_rdn_cert (3903852016927 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5169483677315178560170663972579346656406254444792392501227071445500356726852947033528072603006570280042657665982020842101027101058868359544211842531537715200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3903852016929 : Int)-1) * 5169483677315178560170663972579346656406254444792392501227071445500356726852947033528072603006570280042657665982020842101027101058868359544211842531537715200000000000000000000 < (18354420972321912819854108501295904157257663240090527366589374714341456062530213236363427091988585425584877341150651551740895666422019242627782134588172196410868102841380761893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384864761043531850352054260009366905227754291032492120265328922208741795012085670649225516147286996498758276184815166806553362553342226886480139477929746763532240383501139967 rfl
  have hInt118 : (18354420972321912819854108501295904157257663240090527366589374714341456062530213236363427091988585425584877341150651551740895666422019242627782134588172196410868102841380761893 : Int) * 1099511627776 ≤ (3903852016929 : Int) * 5169483677315178560170663972579346656406254444792392501227071445500356726852947033528072603006570280042657665982020842101027101058868359544211842531537715200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4784618916271646709818609712569979751178500153759900380961742523291614931840861362878847086859283283543899389797205675294473738505526132657731703053607968436467759616498860032 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogP6) / ((1 : Rat) - (q11EdgeS001G020082F03LogY ^ 2))))) + ((q11EdgeS001G020082F03LogUp - q11EdgeS001G020082F03LogDown) / q11EdgeS001G020082F03LogDown)) + ((q11EdgeS001G020082F03LogK : Rat) * L2.hi))) = N3.frac (3903852016929) 1099511627776 := root129_rup_cert (3903852016929 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G020082F03LogPositive.lo = N3.frac (3903852016927) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G020082F03LogPositive.hi = N3.frac (3903852016929) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3903852016927 : Int) * 1099511627776 = (3903852016927 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogP6) / ((1 : Rat) - (q11EdgeS001G020082F03LogY ^ 2))))) + ((q11EdgeS001G020082F03LogK : Rat) * L2.lo))) = q11EdgeS001G020082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3903852016929 : Int) * 1099511627776 = (3903852016929 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G020082F03LogY * q11EdgeS001G020082F03LogP6) / ((1 : Rat) - (q11EdgeS001G020082F03LogY ^ 2))))) + ((q11EdgeS001G020082F03LogUp - q11EdgeS001G020082F03LogDown) / q11EdgeS001G020082F03LogDown)) + ((q11EdgeS001G020082F03LogK : Rat) * L2.hi))) = q11EdgeS001G020082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G020082F03LogValue : QI := ⟨((3903852016927 : Rat) / 1099511627776), ((3903852016929 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G020082F03LogValue_exact : logI q11EdgeS001G020082F03LogArgument = q11EdgeS001G020082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G020082F03LogArgument q11EdgeS001G020082F03LogK q11EdgeS001G020082F03LogPositive q11EdgeS001G020082F03LogValue q11EdgeS001G020082F03LogK_exact q11EdgeS001G020082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F03LogArgument = N3.frac (874556201049735300144766946992573764751089081) (25107932523135541619802086076706002025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25107932523135541619802086076706002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25107932523135541619802086076706002024999999 rfl
  have hInt7 : (0 : Int) * 25107932523135541619802086076706002025000000 < (874556201049735300144766946992573764751089081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 874556201049735300144766946992573764751089080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G020082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082F03LogPositive.lo = N3.frac (3903852016927) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G020082F03LogPositive.hi = N3.frac (3903852016929) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G020082F03LogValue.lo = N3.frac (3903852016927) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G020082F03LogValue.hi = N3.frac (3903852016929) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3903852016927 : Int) * 1099511627776 = (3903852016927 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G020082F03LogPositive.lo = q11EdgeS001G020082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3903852016929 : Int) * 1099511627776 = (3903852016929 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G020082F03LogPositive.hi = q11EdgeS001G020082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G020082F03AtanMagnitude : Rat := ((9856038765783932490247 : Rat) / 177231698950000000000)
def q11EdgeS001G020082F03AtanReduced : Rat := ((177231698950000000000 : Rat) / 9856038765783932490247)
def q11EdgeS001G020082F03AtanRatio : Rat := ((177231698950000000000 : Rat) / 9856038765783932490247)
def q11EdgeS001G020082F03AtanDown : Rat := ((19771463813 : Rat) / 1099511627776)
def q11EdgeS001G020082F03AtanUp : Rat := ((9885731907 : Rat) / 549755813888)
def q11EdgeS001G020082F03AtanIndex : Nat := 0
theorem q11EdgeS001G020082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G020082F03AtanArgument = q11EdgeS001G020082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G020082F03AtanArgument = N3.frac (9856038765783932490247) (177231698950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (177231698950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177231698949999999999 rfl
  have hInt5 : (0 : Int) * 177231698950000000000 ≤ (9856038765783932490247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9856038765783932490247 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G020082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G020082F03AtanMagnitude = N3.frac (9856038765783932490247) (177231698950000000000) := rfl
  have hInt8 : (177231698950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (177231698950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9856038765783932490247 : Int) * 177231698950000000000 = (9856038765783932490247 : Int) * 177231698950000000000 := rfl
  have hBridge11 : q11EdgeS001G020082F03AtanArgument = q11EdgeS001G020082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G020082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G020082F03AtanMagnitude = q11EdgeS001G020082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G020082F03AtanMagnitude = N3.frac (9856038765783932490247) (177231698950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (177231698950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177231698949999999999 rfl
  have hInt5 : (1 : Int) * 177231698950000000000 < (9856038765783932490247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9678807066833932490246 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G020082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (177231698950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9856038765783932490247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9856038765783932490247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 177231698950000000000 * (9856038765783932490247 : Int) = (177231698950000000000 : Int) * 1 * (9856038765783932490247 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G020082F03AtanMagnitude) = N3.frac (177231698950000000000) (9856038765783932490247) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G020082F03AtanReduced = N3.frac (177231698950000000000) (9856038765783932490247) := rfl
  have hInt14 : (9856038765783932490247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9856038765783932490247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (177231698950000000000 : Int) * 9856038765783932490247 = (177231698950000000000 : Int) * 9856038765783932490247 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G020082F03AtanMagnitude) = q11EdgeS001G020082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G020082F03AtanIndex_exact : atIdx q11EdgeS001G020082F03AtanReduced = q11EdgeS001G020082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G020082F03AtanReduced = N3.frac (177231698950000000000) (9856038765783932490247) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9856038765783932490247 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9856038765783932490246 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (177231698950000000000 : Int) * 8 < (1 : Int) * 9856038765783932490247 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8438185174183932490246 rfl
  have hBridge13 : q11EdgeS001G020082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G020082F03AtanIndex]
theorem q11EdgeS001G020082F03AtanRatio_exact : (q11EdgeS001G020082F03AtanReduced - (q11EdgeS001G020082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G020082F03AtanReduced * ((q11EdgeS001G020082F03AtanIndex : Rat) / 4)) = q11EdgeS001G020082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G020082F03AtanReduced = N3.frac (177231698950000000000) (9856038765783932490247) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G020082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G020082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G020082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G020082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9856038765783932490247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9856038765783932490247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((177231698950000000000 : Int) * 1 - (0 : Int) * 9856038765783932490247) * (9856038765783932490247 : Int) = (177231698950000000000 : Int) * 9856038765783932490247 * 1 := rfl
  have hBridge16 : (q11EdgeS001G020082F03AtanReduced - ((q11EdgeS001G020082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (177231698950000000000) (9856038765783932490247) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9856038765783932490247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (177231698950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9856038765783932490247 * 1 := rfl
  have hBridge22 : (q11EdgeS001G020082F03AtanReduced * ((q11EdgeS001G020082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G020082F03AtanReduced * ((q11EdgeS001G020082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9856038765783932490247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9856038765783932490247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (177231698950000000000 : Int) * 1 * (9856038765783932490247 : Int) = (177231698950000000000 : Int) * 9856038765783932490247 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082F03AtanReduced - ((q11EdgeS001G020082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082F03AtanReduced * ((q11EdgeS001G020082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (177231698950000000000) (9856038765783932490247) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G020082F03AtanRatio = N3.frac (177231698950000000000) (9856038765783932490247) := rfl
  have hInt35 : (9856038765783932490247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9856038765783932490247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (177231698950000000000 : Int) * 9856038765783932490247 = (177231698950000000000 : Int) * 9856038765783932490247 := rfl
  have hBridge38 : ((q11EdgeS001G020082F03AtanReduced - ((q11EdgeS001G020082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082F03AtanReduced * ((q11EdgeS001G020082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G020082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G020082F03AtanDown_exact : rdn q11EdgeS001G020082F03AtanRatio = q11EdgeS001G020082F03AtanDown := by
  have hBridge1 : q11EdgeS001G020082F03AtanRatio = N3.frac (177231698950000000000) (9856038765783932490247) := rfl
  have hInt2 : 0 < (9856038765783932490247 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (19771463813 : Int) * 9856038765783932490247 ≤ (177231698950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8798286227446464068189 rfl
  have hInt4 : (177231698950000000000 : Int) * 1099511627776 < ((19771463813 : Int)+1) * 9856038765783932490247 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057752538337468422057 rfl
  have hBridge5 : (rdn q11EdgeS001G020082F03AtanRatio) = N3.frac (19771463813) 1099511627776 := root129_rdn_cert (19771463813 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082F03AtanDown = N3.frac (19771463813) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19771463813 : Int) * 1099511627776 = (19771463813 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G020082F03AtanRatio) = q11EdgeS001G020082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G020082F03AtanUp_exact : rup q11EdgeS001G020082F03AtanRatio = q11EdgeS001G020082F03AtanUp := by
  have hBridge1 : q11EdgeS001G020082F03AtanRatio = N3.frac (177231698950000000000) (9856038765783932490247) := rfl
  have hInt2 : 0 < (9856038765783932490247 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((19771463814 : Int)-1) * 9856038765783932490247 < (177231698950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8798286227446464068188 rfl
  have hInt4 : (177231698950000000000 : Int) * 1099511627776 ≤ (19771463814 : Int) * 9856038765783932490247 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1057752538337468422058 rfl
  have hBridge5 : (rup q11EdgeS001G020082F03AtanRatio) = N3.frac (19771463814) 1099511627776 := root129_rup_cert (19771463814 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082F03AtanUp = N3.frac (9885731907) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19771463814 : Int) * 549755813888 = (9885731907 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G020082F03AtanRatio) = q11EdgeS001G020082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G020082F03AtanH0 : Rat := ((8946531612316793292379479972052925500887598016006016809971319461975165259089784624581822846012851370650676186069435346298013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G020082F03AtanH1 : Rat := ((2466586496071507857212958885241153709857732444232803601217215263859233343135000557652548497793566683 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G020082F03AtanH2 : Rat := ((1224142285206790900359954678787411750675715996233050354222826510504616268013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G020082F03AtanH3 : Rat := ((144652282898342320190799594402882907694471314915279 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G020082F03AtanH4 : Rat := ((13294665818729142005277215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G020082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082F03AtanP1 : Rat := ((390910781308768498969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G020082F03AtanP2 : Rat := ((152811238943431831255676955533569354062961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G020082F03AtanP3 : Rat := ((59735560808137848850573533409720139934481575627420369489587209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G020082F03AtanP4 : Rat := ((23351274747426617095637800432751484778895341640563971764147749122675436198352087521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G020082F03AtanP5 : Rat := ((9128265056072254681819355416386618851145044899760248971088323893173918959961966522146965716226886265849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G020082F03AtanP6 : Rat := ((3568337225062734569655515423649118438979248534490520398643664255838245676286849325995030177283224382798485896615877216409681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G020082F03AtanH6_exact : hsum (-q11EdgeS001G020082F03AtanDown ^ 2) 6 0 = q11EdgeS001G020082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G020082F03AtanDown = N3.frac (19771463813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19771463813 : Int) * (19771463813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (390910781308768498969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F03AtanDown ^ 2) = (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) := pow_two q11EdgeS001G020082F03AtanDown
  have hBridge8 : (q11EdgeS001G020082F03AtanDown ^ 2) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F03AtanDown ^ 2)) = N3.frac (-390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G020082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G020082F03AtanH5_exact : hsum (-q11EdgeS001G020082F03AtanDown ^ 2) 5 1 = q11EdgeS001G020082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G020082F03AtanDown = N3.frac (19771463813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19771463813 : Int) * (19771463813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (390910781308768498969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F03AtanDown ^ 2) = (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) := pow_two q11EdgeS001G020082F03AtanDown
  have hBridge8 : (q11EdgeS001G020082F03AtanDown ^ 2) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F03AtanDown ^ 2)) = N3.frac (-390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-390910781308768498969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F03AtanDown ^ 2)) * q11EdgeS001G020082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082F03AtanDown ^ 2)) * q11EdgeS001G020082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082F03AtanDown ^ 2)) * q11EdgeS001G020082F03AtanH6)) = q11EdgeS001G020082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F03AtanDown ^ 2) 5 0 q11EdgeS001G020082F03AtanH6 q11EdgeS001G020082F03AtanH5 q11EdgeS001G020082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dd342379bbadbee7 : q11EdgeS001G020082F03AtanH4 = N3.frac (13294665818729142005277215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G020082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F03AtanH4_exact : hsum (-q11EdgeS001G020082F03AtanDown ^ 2) 4 2 = q11EdgeS001G020082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G020082F03AtanDown = N3.frac (19771463813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19771463813 : Int) * (19771463813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (390910781308768498969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F03AtanDown ^ 2) = (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) := pow_two q11EdgeS001G020082F03AtanDown
  have hBridge8 : (q11EdgeS001G020082F03AtanDown ^ 2) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F03AtanDown ^ 2)) = N3.frac (-390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F03AtanH4 = N3.frac (13294665818729142005277215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd342379bbadbee7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-390910781308768498969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-390910781308768498969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F03AtanDown ^ 2)) * q11EdgeS001G020082F03AtanH5) = N3.frac (-390910781308768498969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-390910781308768498969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294665818729142005277215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082F03AtanDown ^ 2)) * q11EdgeS001G020082F03AtanH5)) = N3.frac (13294665818729142005277215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294665818729142005277215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294665818729142005277215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082F03AtanDown ^ 2)) * q11EdgeS001G020082F03AtanH5)) = q11EdgeS001G020082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F03AtanDown ^ 2) 4 1 q11EdgeS001G020082F03AtanH5 q11EdgeS001G020082F03AtanH4 q11EdgeS001G020082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fe28ce4da85da929 : q11EdgeS001G020082F03AtanH3 = N3.frac (144652282898342320190799594402882907694471314915279) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G020082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F03AtanH3_exact : hsum (-q11EdgeS001G020082F03AtanDown ^ 2) 3 3 = q11EdgeS001G020082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G020082F03AtanDown = N3.frac (19771463813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19771463813 : Int) * (19771463813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (390910781308768498969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F03AtanDown ^ 2) = (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) := pow_two q11EdgeS001G020082F03AtanDown
  have hBridge8 : (q11EdgeS001G020082F03AtanDown ^ 2) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F03AtanDown ^ 2)) = N3.frac (-390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F03AtanH3 = N3.frac (144652282898342320190799594402882907694471314915279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fe28ce4da85da929
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F03AtanH4 = N3.frac (13294665818729142005277215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd342379bbadbee7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-390910781308768498969 : Int) * (13294665818729142005277215 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-5197028202438387337886290861301607352286691335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F03AtanDown ^ 2)) * q11EdgeS001G020082F03AtanH4) = N3.frac (-5197028202438387337886290861301607352286691335) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-5197028202438387337886290861301607352286691335 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144652282898342320190799594402882907694471314915279 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082F03AtanDown ^ 2)) * q11EdgeS001G020082F03AtanH4)) = N3.frac (144652282898342320190799594402882907694471314915279) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144652282898342320190799594402882907694471314915279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144652282898342320190799594402882907694471314915279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082F03AtanDown ^ 2)) * q11EdgeS001G020082F03AtanH4)) = q11EdgeS001G020082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F03AtanDown ^ 2) 3 2 q11EdgeS001G020082F03AtanH4 q11EdgeS001G020082F03AtanH3 q11EdgeS001G020082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_195e76a5a7e2b64d : q11EdgeS001G020082F03AtanH2 = N3.frac (1224142285206790900359954678787411750675715996233050354222826510504616268013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G020082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F03AtanH2_exact : hsum (-q11EdgeS001G020082F03AtanDown ^ 2) 2 4 = q11EdgeS001G020082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G020082F03AtanDown = N3.frac (19771463813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19771463813 : Int) * (19771463813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (390910781308768498969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F03AtanDown ^ 2) = (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) := pow_two q11EdgeS001G020082F03AtanDown
  have hBridge8 : (q11EdgeS001G020082F03AtanDown ^ 2) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F03AtanDown ^ 2)) = N3.frac (-390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F03AtanH2 = N3.frac (1224142285206790900359954678787411750675715996233050354222826510504616268013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_195e76a5a7e2b64d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F03AtanH3 = N3.frac (144652282898342320190799594402882907694471314915279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fe28ce4da85da929
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-390910781308768498969 : Int) * (144652282898342320190799594402882907694471314915279 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-56546136925888008254097845486156158546068860350716751089317398233847351 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F03AtanDown ^ 2)) * q11EdgeS001G020082F03AtanH3) = N3.frac (-56546136925888008254097845486156158546068860350716751089317398233847351) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-56546136925888008254097845486156158546068860350716751089317398233847351 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224142285206790900359954678787411750675715996233050354222826510504616268013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082F03AtanDown ^ 2)) * q11EdgeS001G020082F03AtanH3)) = N3.frac (1224142285206790900359954678787411750675715996233050354222826510504616268013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224142285206790900359954678787411750675715996233050354222826510504616268013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224142285206790900359954678787411750675715996233050354222826510504616268013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082F03AtanDown ^ 2)) * q11EdgeS001G020082F03AtanH3)) = q11EdgeS001G020082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F03AtanDown ^ 2) 2 3 q11EdgeS001G020082F03AtanH3 q11EdgeS001G020082F03AtanH2 q11EdgeS001G020082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8545604471656ba1 : q11EdgeS001G020082F03AtanH1 = N3.frac (2466586496071507857212958885241153709857732444232803601217215263859233343135000557652548497793566683) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G020082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F03AtanH1_exact : hsum (-q11EdgeS001G020082F03AtanDown ^ 2) 1 5 = q11EdgeS001G020082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G020082F03AtanDown = N3.frac (19771463813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19771463813 : Int) * (19771463813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (390910781308768498969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F03AtanDown ^ 2) = (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) := pow_two q11EdgeS001G020082F03AtanDown
  have hBridge8 : (q11EdgeS001G020082F03AtanDown ^ 2) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F03AtanDown ^ 2)) = N3.frac (-390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F03AtanH1 = N3.frac (2466586496071507857212958885241153709857732444232803601217215263859233343135000557652548497793566683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8545604471656ba1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F03AtanH2 = N3.frac (1224142285206790900359954678787411750675715996233050354222826510504616268013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_195e76a5a7e2b64d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-390910781308768498969 : Int) * (1224142285206790900359954678787411750675715996233050354222826510504616268013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-478530417143287953291185384678982508391279089130348071617793175430440141639277623972712618178597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F03AtanDown ^ 2)) * q11EdgeS001G020082F03AtanH2) = N3.frac (-478530417143287953291185384678982508391279089130348071617793175430440141639277623972712618178597) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-478530417143287953291185384678982508391279089130348071617793175430440141639277623972712618178597 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466586496071507857212958885241153709857732444232803601217215263859233343135000557652548497793566683 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082F03AtanDown ^ 2)) * q11EdgeS001G020082F03AtanH2)) = N3.frac (2466586496071507857212958885241153709857732444232803601217215263859233343135000557652548497793566683) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466586496071507857212958885241153709857732444232803601217215263859233343135000557652548497793566683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466586496071507857212958885241153709857732444232803601217215263859233343135000557652548497793566683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082F03AtanDown ^ 2)) * q11EdgeS001G020082F03AtanH2)) = q11EdgeS001G020082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F03AtanDown ^ 2) 1 4 q11EdgeS001G020082F03AtanH2 q11EdgeS001G020082F03AtanH1 q11EdgeS001G020082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7fcbeb5791af5a7a : q11EdgeS001G020082F03AtanH0 = N3.frac (8946531612316793292379479972052925500887598016006016809971319461975165259089784624581822846012851370650676186069435346298013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G020082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F03AtanH0_exact : hsum (-q11EdgeS001G020082F03AtanDown ^ 2) 0 6 = q11EdgeS001G020082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G020082F03AtanDown = N3.frac (19771463813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19771463813 : Int) * (19771463813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (390910781308768498969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F03AtanDown ^ 2) = (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) := pow_two q11EdgeS001G020082F03AtanDown
  have hBridge8 : (q11EdgeS001G020082F03AtanDown ^ 2) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F03AtanDown ^ 2)) = N3.frac (-390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F03AtanH0 = N3.frac (8946531612316793292379479972052925500887598016006016809971319461975165259089784624581822846012851370650676186069435346298013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7fcbeb5791af5a7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F03AtanH1 = N3.frac (2466586496071507857212958885241153709857732444232803601217215263859233343135000557652548497793566683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8545604471656ba1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-390910781308768498969 : Int) * (2466586496071507857212958885241153709857732444232803601217215263859233343135000557652548497793566683 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-964215254344970778279958937510643664832556147242661986915208438178751198570114809898303102826215274728304816134718249827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F03AtanDown ^ 2)) * q11EdgeS001G020082F03AtanH1) = N3.frac (-964215254344970778279958937510643664832556147242661986915208438178751198570114809898303102826215274728304816134718249827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-964215254344970778279958937510643664832556147242661986915208438178751198570114809898303102826215274728304816134718249827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946531612316793292379479972052925500887598016006016809971319461975165259089784624581822846012851370650676186069435346298013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082F03AtanDown ^ 2)) * q11EdgeS001G020082F03AtanH1)) = N3.frac (8946531612316793292379479972052925500887598016006016809971319461975165259089784624581822846012851370650676186069435346298013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946531612316793292379479972052925500887598016006016809971319461975165259089784624581822846012851370650676186069435346298013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946531612316793292379479972052925500887598016006016809971319461975165259089784624581822846012851370650676186069435346298013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082F03AtanDown ^ 2)) * q11EdgeS001G020082F03AtanH1)) = q11EdgeS001G020082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F03AtanDown ^ 2) 0 5 q11EdgeS001G020082F03AtanH1 q11EdgeS001G020082F03AtanH0 q11EdgeS001G020082F03AtanH1_exact hBridge33
theorem q11EdgeS001G020082F03AtanP0_exact : (q11EdgeS001G020082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G020082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G020082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e7c5f5accec4fc36 : q11EdgeS001G020082F03AtanP1 = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G020082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F03AtanP1_exact : (q11EdgeS001G020082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G020082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G020082F03AtanP1 = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e7c5f5accec4fc36
  have hBridge2 : q11EdgeS001G020082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082F03AtanDown = N3.frac (19771463813) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19771463813 : Int) * (19771463813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (390910781308768498969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F03AtanDown ^ 2) = (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) := pow_two q11EdgeS001G020082F03AtanDown
  have hBridge10 : (q11EdgeS001G020082F03AtanDown ^ 2) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (390910781308768498969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (390910781308768498969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F03AtanP0 * (q11EdgeS001G020082F03AtanDown ^ 2)) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (390910781308768498969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (390910781308768498969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F03AtanP0 * (q11EdgeS001G020082F03AtanDown ^ 2)) = q11EdgeS001G020082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F03AtanDown ^ 2) 0 q11EdgeS001G020082F03AtanP0 q11EdgeS001G020082F03AtanP1 q11EdgeS001G020082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f06f3ccdc0911b63 : q11EdgeS001G020082F03AtanP2 = N3.frac (152811238943431831255676955533569354062961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G020082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F03AtanP2_exact : (q11EdgeS001G020082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G020082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G020082F03AtanP2 = N3.frac (152811238943431831255676955533569354062961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f06f3ccdc0911b63
  have hBridge2 : q11EdgeS001G020082F03AtanP1 = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e7c5f5accec4fc36
  have hBridge3 : q11EdgeS001G020082F03AtanDown = N3.frac (19771463813) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19771463813 : Int) * (19771463813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (390910781308768498969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F03AtanDown ^ 2) = (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) := pow_two q11EdgeS001G020082F03AtanDown
  have hBridge10 : (q11EdgeS001G020082F03AtanDown ^ 2) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (390910781308768498969 : Int) * (390910781308768498969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (152811238943431831255676955533569354062961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F03AtanP1 * (q11EdgeS001G020082F03AtanDown ^ 2)) = N3.frac (152811238943431831255676955533569354062961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (152811238943431831255676955533569354062961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (152811238943431831255676955533569354062961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F03AtanP1 * (q11EdgeS001G020082F03AtanDown ^ 2)) = q11EdgeS001G020082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F03AtanDown ^ 2) 1 q11EdgeS001G020082F03AtanP1 q11EdgeS001G020082F03AtanP2 q11EdgeS001G020082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_694c5c0c8d4f7368 : q11EdgeS001G020082F03AtanP3 = N3.frac (59735560808137848850573533409720139934481575627420369489587209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G020082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F03AtanP3_exact : (q11EdgeS001G020082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G020082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G020082F03AtanP3 = N3.frac (59735560808137848850573533409720139934481575627420369489587209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_694c5c0c8d4f7368
  have hBridge2 : q11EdgeS001G020082F03AtanP2 = N3.frac (152811238943431831255676955533569354062961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f06f3ccdc0911b63
  have hBridge3 : q11EdgeS001G020082F03AtanDown = N3.frac (19771463813) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19771463813 : Int) * (19771463813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (390910781308768498969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F03AtanDown ^ 2) = (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) := pow_two q11EdgeS001G020082F03AtanDown
  have hBridge10 : (q11EdgeS001G020082F03AtanDown ^ 2) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (152811238943431831255676955533569354062961 : Int) * (390910781308768498969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (59735560808137848850573533409720139934481575627420369489587209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F03AtanP2 * (q11EdgeS001G020082F03AtanDown ^ 2)) = N3.frac (59735560808137848850573533409720139934481575627420369489587209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59735560808137848850573533409720139934481575627420369489587209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (59735560808137848850573533409720139934481575627420369489587209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F03AtanP2 * (q11EdgeS001G020082F03AtanDown ^ 2)) = q11EdgeS001G020082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F03AtanDown ^ 2) 2 q11EdgeS001G020082F03AtanP2 q11EdgeS001G020082F03AtanP3 q11EdgeS001G020082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1c04a6f2a06a21d7 : q11EdgeS001G020082F03AtanP4 = N3.frac (23351274747426617095637800432751484778895341640563971764147749122675436198352087521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G020082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F03AtanP4_exact : (q11EdgeS001G020082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G020082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G020082F03AtanP4 = N3.frac (23351274747426617095637800432751484778895341640563971764147749122675436198352087521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1c04a6f2a06a21d7
  have hBridge2 : q11EdgeS001G020082F03AtanP3 = N3.frac (59735560808137848850573533409720139934481575627420369489587209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_694c5c0c8d4f7368
  have hBridge3 : q11EdgeS001G020082F03AtanDown = N3.frac (19771463813) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19771463813 : Int) * (19771463813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (390910781308768498969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F03AtanDown ^ 2) = (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) := pow_two q11EdgeS001G020082F03AtanDown
  have hBridge10 : (q11EdgeS001G020082F03AtanDown ^ 2) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59735560808137848850573533409720139934481575627420369489587209 : Int) * (390910781308768498969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (23351274747426617095637800432751484778895341640563971764147749122675436198352087521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F03AtanP3 * (q11EdgeS001G020082F03AtanDown ^ 2)) = N3.frac (23351274747426617095637800432751484778895341640563971764147749122675436198352087521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23351274747426617095637800432751484778895341640563971764147749122675436198352087521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (23351274747426617095637800432751484778895341640563971764147749122675436198352087521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F03AtanP3 * (q11EdgeS001G020082F03AtanDown ^ 2)) = q11EdgeS001G020082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F03AtanDown ^ 2) 3 q11EdgeS001G020082F03AtanP3 q11EdgeS001G020082F03AtanP4 q11EdgeS001G020082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_47eb066fb6927840 : q11EdgeS001G020082F03AtanP5 = N3.frac (9128265056072254681819355416386618851145044899760248971088323893173918959961966522146965716226886265849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G020082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F03AtanP5_exact : (q11EdgeS001G020082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G020082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G020082F03AtanP5 = N3.frac (9128265056072254681819355416386618851145044899760248971088323893173918959961966522146965716226886265849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_47eb066fb6927840
  have hBridge2 : q11EdgeS001G020082F03AtanP4 = N3.frac (23351274747426617095637800432751484778895341640563971764147749122675436198352087521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1c04a6f2a06a21d7
  have hBridge3 : q11EdgeS001G020082F03AtanDown = N3.frac (19771463813) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19771463813 : Int) * (19771463813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (390910781308768498969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F03AtanDown ^ 2) = (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) := pow_two q11EdgeS001G020082F03AtanDown
  have hBridge10 : (q11EdgeS001G020082F03AtanDown ^ 2) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23351274747426617095637800432751484778895341640563971764147749122675436198352087521 : Int) * (390910781308768498969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (9128265056072254681819355416386618851145044899760248971088323893173918959961966522146965716226886265849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F03AtanP4 * (q11EdgeS001G020082F03AtanDown ^ 2)) = N3.frac (9128265056072254681819355416386618851145044899760248971088323893173918959961966522146965716226886265849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9128265056072254681819355416386618851145044899760248971088323893173918959961966522146965716226886265849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (9128265056072254681819355416386618851145044899760248971088323893173918959961966522146965716226886265849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F03AtanP4 * (q11EdgeS001G020082F03AtanDown ^ 2)) = q11EdgeS001G020082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F03AtanDown ^ 2) 4 q11EdgeS001G020082F03AtanP4 q11EdgeS001G020082F03AtanP5 q11EdgeS001G020082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a1613c8e09abb5a0 : q11EdgeS001G020082F03AtanP6 = N3.frac (3568337225062734569655515423649118438979248534490520398643664255838245676286849325995030177283224382798485896615877216409681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G020082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F03AtanP6_exact : (q11EdgeS001G020082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G020082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G020082F03AtanP6 = N3.frac (3568337225062734569655515423649118438979248534490520398643664255838245676286849325995030177283224382798485896615877216409681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a1613c8e09abb5a0
  have hBridge2 : q11EdgeS001G020082F03AtanP5 = N3.frac (9128265056072254681819355416386618851145044899760248971088323893173918959961966522146965716226886265849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_47eb066fb6927840
  have hBridge3 : q11EdgeS001G020082F03AtanDown = N3.frac (19771463813) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19771463813 : Int) * (19771463813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (390910781308768498969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F03AtanDown ^ 2) = (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanDown) := pow_two q11EdgeS001G020082F03AtanDown
  have hBridge10 : (q11EdgeS001G020082F03AtanDown ^ 2) = N3.frac (390910781308768498969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9128265056072254681819355416386618851145044899760248971088323893173918959961966522146965716226886265849 : Int) * (390910781308768498969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3568337225062734569655515423649118438979248534490520398643664255838245676286849325995030177283224382798485896615877216409681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F03AtanP5 * (q11EdgeS001G020082F03AtanDown ^ 2)) = N3.frac (3568337225062734569655515423649118438979248534490520398643664255838245676286849325995030177283224382798485896615877216409681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3568337225062734569655515423649118438979248534490520398643664255838245676286849325995030177283224382798485896615877216409681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3568337225062734569655515423649118438979248534490520398643664255838245676286849325995030177283224382798485896615877216409681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F03AtanP5 * (q11EdgeS001G020082F03AtanDown ^ 2)) = q11EdgeS001G020082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F03AtanDown ^ 2) 5 q11EdgeS001G020082F03AtanP5 q11EdgeS001G020082F03AtanP6 q11EdgeS001G020082F03AtanP5_exact hBridge19
def q11EdgeS001G020082F03AtanSeries : QI := ⟨((2779947091874995047945951056676140127360053386452880757109828197979881199110278499043897368142317493169162433721747421765734421082788735669946612046083608140227 : Rat) / (45045 * 2 ^ 520)), ((2779947092015614211395423846903427281819954025982272935879877434249461179719324887305897780717841538016498320225662053719665846909496782245950434438988858533437 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G020082F03AtanShifted : QI := ⟨((2779947091874995047945951056676140127360053386452880757109828197979881199110278499043897368142317493169162433721747421765734421082788735669946612046083608140227 : Rat) / (45045 * 2 ^ 520)), ((2779947092015614211395423846903427281819954025982272935879877434249461179719324887305897780717841538016498320225662053719665846909496782245950434438988858533437 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G020082F03AtanPositive : QI := ⟨((4579251312839628716984518655250977578008888538303996377711439418325065629404915853758837091854776940473717462058059425535647187259474632921028938553304530681010273588763186807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4579251312842310814690789537222885106714262301259966103748461122407687546386126188623635301890404164194592012573003553248398808633476730712733292310524290449392412656621562249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G020082F03AtanValue : QI := ⟨((853669746505 : Rat) / 549755813888), ((426834873253 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_2b0feb06216d9814 : q11EdgeS001G020082F03AtanSeries.lo = N3.frac (2779947091874995047945951056676140127360053386452880757109828197979881199110278499043897368142317493169162433721747421765734421082788735669946612046083608140227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f2065b491d17a9c : q11EdgeS001G020082F03AtanSeries.hi = N3.frac (2779947092015614211395423846903427281819954025982272935879877434249461179719324887305897780717841538016498320225662053719665846909496782245950434438988858533437) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F03AtanSeries_exact : atser q11EdgeS001G020082F03AtanRatio = q11EdgeS001G020082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G020082F03AtanRatio q11EdgeS001G020082F03AtanDown q11EdgeS001G020082F03AtanUp q11EdgeS001G020082F03AtanH0 q11EdgeS001G020082F03AtanP6 q11EdgeS001G020082F03AtanSeries
    q11EdgeS001G020082F03AtanDown_exact q11EdgeS001G020082F03AtanUp_exact q11EdgeS001G020082F03AtanH0_exact q11EdgeS001G020082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F03AtanDown = N3.frac (19771463813) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G020082F03AtanUp = N3.frac (9885731907) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G020082F03AtanH0 = N3.frac (8946531612316793292379479972052925500887598016006016809971319461975165259089784624581822846012851370650676186069435346298013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7fcbeb5791af5a7a
  have hBridge7 : q11EdgeS001G020082F03AtanP6 = N3.frac (3568337225062734569655515423649118438979248534490520398643664255838245676286849325995030177283224382798485896615877216409681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a1613c8e09abb5a0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (19771463813 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19771463813 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G020082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (19771463813 : Int) * (8946531612316793292379479972052925500887598016006016809971319461975165259089784624581822846012851370650676186069435346298013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (176886026024782023672482016931202667861584043553953556148617640310304609424788446022883300657519762207767294476852695654674287543303569 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanH0) = N3.frac (176886026024782023672482016931202667861584043553953556148617640310304609424788446022883300657519762207767294476852695654674287543303569) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19771463813 : Int) * (3568337225062734569655515423649118438979248534490520398643664255838245676286849325995030177283224382798485896615877216409681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (70551250317908693198768151074541909625629261057612606453321542116027448370109153656694179367998245536459523576131675545495177674373653 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanP6) = N3.frac (70551250317908693198768151074541909625629261057612606453321542116027448370109153656694179367998245536459523576131675545495177674373653) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (70551250317908693198768151074541909625629261057612606453321542116027448370109153656694179367998245536459523576131675545495177674373653 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (70551250317908693198768151074541909625629261057612606453321542116027448370109153656694179367998245536459523576131675545495177674373653 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanP6) / (13 : Rat)) = N3.frac (70551250317908693198768151074541909625629261057612606453321542116027448370109153656694179367998245536459523576131675545495177674373653) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((176886026024782023672482016931202667861584043553953556148617640310304609424788446022883300657519762207767294476852695654674287543303569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (70551250317908693198768151074541909625629261057612606453321542116027448370109153656694179367998245536459523576131675545495177674373653 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2779947091874995047945951056676140127360053386452880757109828197979881199110278499043897368142317493169162433721747421765734421082788735669946612046083608140227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanH0) - ((q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanP6) / (13 : Rat))) = N3.frac (2779947091874995047945951056676140127360053386452880757109828197979881199110278499043897368142317493169162433721747421765734421082788735669946612046083608140227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((176886026024782023672482016931202667861584043553953556148617640310304609424788446022883300657519762207767294476852695654674287543303569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (70551250317908693198768151074541909625629261057612606453321542116027448370109153656694179367998245536459523576131675545495177674373653 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2779947091874995047946439976840843234603920849739827332543533808759010454473000017330761438359522349604003324384767649607302085581171328181476893627367017555517 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanH0) + ((q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanP6) / (13 : Rat))) = N3.frac (2779947091874995047946439976840843234603920849739827332543533808759010454473000017330761438359522349604003324384767649607302085581171328181476893627367017555517) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9885731907 : Int) * 1099511627776 - (19771463813 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G020082F03AtanUp - q11EdgeS001G020082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2779947091874995047946439976840843234603920849739827332543533808759010454473000017330761438359522349604003324384767649607302085581171328181476893627367017555517 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2779947092015614211395423846903427281819954025982272935879877434249461179719324887305897780717841538016498320225662053719665846909496782245950434438988858533437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanH0) + ((q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G020082F03AtanUp - q11EdgeS001G020082F03AtanDown)) = N3.frac (2779947092015614211395423846903427281819954025982272935879877434249461179719324887305897780717841538016498320225662053719665846909496782245950434438988858533437) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G020082F03AtanSeries.lo = N3.frac (2779947091874995047945951056676140127360053386452880757109828197979881199110278499043897368142317493169162433721747421765734421082788735669946612046083608140227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b0feb06216d9814
  have hBridge52 : q11EdgeS001G020082F03AtanSeries.hi = N3.frac (2779947092015614211395423846903427281819954025982272935879877434249461179719324887305897780717841538016498320225662053719665846909496782245950434438988858533437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f2065b491d17a9c
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2779947091874995047945951056676140127360053386452880757109828197979881199110278499043897368142317493169162433721747421765734421082788735669946612046083608140227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2779947091874995047945951056676140127360053386452880757109828197979881199110278499043897368142317493169162433721747421765734421082788735669946612046083608140227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanH0) - ((q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanP6) / (13 : Rat))) = q11EdgeS001G020082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2779947092015614211395423846903427281819954025982272935879877434249461179719324887305897780717841538016498320225662053719665846909496782245950434438988858533437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2779947092015614211395423846903427281819954025982272935879877434249461179719324887305897780717841538016498320225662053719665846909496782245950434438988858533437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanH0) + ((q11EdgeS001G020082F03AtanDown * q11EdgeS001G020082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G020082F03AtanUp - q11EdgeS001G020082F03AtanDown)) = q11EdgeS001G020082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_50c8bbe189513fab : q11EdgeS001G020082F03AtanShifted.lo = N3.frac (2779947091874995047945951056676140127360053386452880757109828197979881199110278499043897368142317493169162433721747421765734421082788735669946612046083608140227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7cdb020e4ec2d333 : q11EdgeS001G020082F03AtanShifted.hi = N3.frac (2779947092015614211395423846903427281819954025982272935879877434249461179719324887305897780717841538016498320225662053719665846909496782245950434438988858533437) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F03AtanShifted_exact : atanS q11EdgeS001G020082F03AtanReduced = q11EdgeS001G020082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G020082F03AtanReduced q11EdgeS001G020082F03AtanRatio q11EdgeS001G020082F03AtanIndex q11EdgeS001G020082F03AtanSeries q11EdgeS001G020082F03AtanShifted
    q11EdgeS001G020082F03AtanIndex_exact q11EdgeS001G020082F03AtanRatio_exact q11EdgeS001G020082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F03AtanSeries.lo = N3.frac (2779947091874995047945951056676140127360053386452880757109828197979881199110278499043897368142317493169162433721747421765734421082788735669946612046083608140227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b0feb06216d9814
  have hBridge5 : q11EdgeS001G020082F03AtanSeries.hi = N3.frac (2779947092015614211395423846903427281819954025982272935879877434249461179719324887305897780717841538016498320225662053719665846909496782245950434438988858533437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f2065b491d17a9c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2779947091874995047945951056676140127360053386452880757109828197979881199110278499043897368142317493169162433721747421765734421082788735669946612046083608140227 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2779947091874995047945951056676140127360053386452880757109828197979881199110278499043897368142317493169162433721747421765734421082788735669946612046083608140227 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G020082F03AtanSeries.lo) = N3.frac (2779947091874995047945951056676140127360053386452880757109828197979881199110278499043897368142317493169162433721747421765734421082788735669946612046083608140227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2779947092015614211395423846903427281819954025982272935879877434249461179719324887305897780717841538016498320225662053719665846909496782245950434438988858533437 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2779947092015614211395423846903427281819954025982272935879877434249461179719324887305897780717841538016498320225662053719665846909496782245950434438988858533437 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G020082F03AtanSeries.hi) = N3.frac (2779947092015614211395423846903427281819954025982272935879877434249461179719324887305897780717841538016498320225662053719665846909496782245950434438988858533437) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G020082F03AtanShifted.lo = N3.frac (2779947091874995047945951056676140127360053386452880757109828197979881199110278499043897368142317493169162433721747421765734421082788735669946612046083608140227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50c8bbe189513fab
  have hBridge17 : q11EdgeS001G020082F03AtanShifted.hi = N3.frac (2779947092015614211395423846903427281819954025982272935879877434249461179719324887305897780717841538016498320225662053719665846909496782245950434438988858533437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7cdb020e4ec2d333
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2779947091874995047945951056676140127360053386452880757109828197979881199110278499043897368142317493169162433721747421765734421082788735669946612046083608140227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2779947091874995047945951056676140127360053386452880757109828197979881199110278499043897368142317493169162433721747421765734421082788735669946612046083608140227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G020082F03AtanSeries.lo) = q11EdgeS001G020082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2779947092015614211395423846903427281819954025982272935879877434249461179719324887305897780717841538016498320225662053719665846909496782245950434438988858533437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2779947092015614211395423846903427281819954025982272935879877434249461179719324887305897780717841538016498320225662053719665846909496782245950434438988858533437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G020082F03AtanSeries.hi) = q11EdgeS001G020082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G020082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_15c7770ca8d53839 : q11EdgeS001G020082F03AtanPositive.lo = N3.frac (4579251312839628716984518655250977578008888538303996377711439418325065629404915853758837091854776940473717462058059425535647187259474632921028938553304530681010273588763186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fb2000d5af985d9f : q11EdgeS001G020082F03AtanPositive.hi = N3.frac (4579251312842310814690789537222885106714262301259966103748461122407687546386126188623635301890404164194592012573003553248398808633476730712733292310524290449392412656621562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F03AtanPositive_exact : atanP q11EdgeS001G020082F03AtanMagnitude = q11EdgeS001G020082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G020082F03AtanMagnitude q11EdgeS001G020082F03AtanReduced q11EdgeS001G020082F03AtanShifted q11EdgeS001G020082F03AtanPositive
    q11EdgeS001G020082F03AtanReduced_exact q11EdgeS001G020082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F03AtanMagnitude = N3.frac (9856038765783932490247) (177231698950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (177231698950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177231698949999999999 rfl
  have hInt7 : (1 : Int) * 177231698950000000000 < (9856038765783932490247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9678807066833932490246 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G020082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G020082F03AtanShifted.lo = N3.frac (2779947091874995047945951056676140127360053386452880757109828197979881199110278499043897368142317493169162433721747421765734421082788735669946612046083608140227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50c8bbe189513fab
  have hBridge24 : q11EdgeS001G020082F03AtanShifted.hi = N3.frac (2779947092015614211395423846903427281819954025982272935879877434249461179719324887305897780717841538016498320225662053719665846909496782245950434438988858533437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7cdb020e4ec2d333
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2779947092015614211395423846903427281819954025982272935879877434249461179719324887305897780717841538016498320225662053719665846909496782245950434438988858533437 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4579251312839628716984518655250977578008888538303996377711439418325065629404915853758837091854776940473717462058059425535647187259474632921028938553304530681010273588763186807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082F03AtanShifted.hi) = N3.frac (4579251312839628716984518655250977578008888538303996377711439418325065629404915853758837091854776940473717462058059425535647187259474632921028938553304530681010273588763186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2779947091874995047945951056676140127360053386452880757109828197979881199110278499043897368142317493169162433721747421765734421082788735669946612046083608140227 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4579251312842310814690789537222885106714262301259966103748461122407687546386126188623635301890404164194592012573003553248398808633476730712733292310524290449392412656621562249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082F03AtanShifted.lo) = N3.frac (4579251312842310814690789537222885106714262301259966103748461122407687546386126188623635301890404164194592012573003553248398808633476730712733292310524290449392412656621562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G020082F03AtanPositive.lo = N3.frac (4579251312839628716984518655250977578008888538303996377711439418325065629404915853758837091854776940473717462058059425535647187259474632921028938553304530681010273588763186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15c7770ca8d53839
  have hBridge46 : q11EdgeS001G020082F03AtanPositive.hi = N3.frac (4579251312842310814690789537222885106714262301259966103748461122407687546386126188623635301890404164194592012573003553248398808633476730712733292310524290449392412656621562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb2000d5af985d9f
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4579251312839628716984518655250977578008888538303996377711439418325065629404915853758837091854776940473717462058059425535647187259474632921028938553304530681010273588763186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4579251312839628716984518655250977578008888538303996377711439418325065629404915853758837091854776940473717462058059425535647187259474632921028938553304530681010273588763186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082F03AtanShifted.hi) = q11EdgeS001G020082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4579251312842310814690789537222885106714262301259966103748461122407687546386126188623635301890404164194592012573003553248398808633476730712733292310524290449392412656621562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4579251312842310814690789537222885106714262301259966103748461122407687546386126188623635301890404164194592012573003553248398808633476730712733292310524290449392412656621562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082F03AtanShifted.lo) = q11EdgeS001G020082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G020082F03AtanValue_exact : atanI q11EdgeS001G020082F03AtanArgument = q11EdgeS001G020082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G020082F03AtanArgument q11EdgeS001G020082F03AtanMagnitude q11EdgeS001G020082F03AtanPositive q11EdgeS001G020082F03AtanValue
    q11EdgeS001G020082F03AtanMagnitude_exact q11EdgeS001G020082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F03AtanArgument = N3.frac (9856038765783932490247) (177231698950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (177231698950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177231698949999999999 rfl
  have hInt7 : (0 : Int) * 177231698950000000000 ≤ (9856038765783932490247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9856038765783932490247 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G020082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082F03AtanPositive.lo = N3.frac (4579251312839628716984518655250977578008888538303996377711439418325065629404915853758837091854776940473717462058059425535647187259474632921028938553304530681010273588763186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15c7770ca8d53839
  have hBridge10 : q11EdgeS001G020082F03AtanPositive.hi = N3.frac (4579251312842310814690789537222885106714262301259966103748461122407687546386126188623635301890404164194592012573003553248398808633476730712733292310524290449392412656621562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb2000d5af985d9f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1707339493010 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4579251312839628716984518655250977578008888538303996377711439418325065629404915853758837091854776940473717462058059425535647187259474632921028938553304530681010273588763186807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2681887569330150374615929015141393325224366927953236056533159155408531533287332962460894411960668024479577182537291801260082858370041067103157985305720141760112748749737951232 rfl
  have hInt13 : (4579251312839628716984518655250977578008888538303996377711439418325065629404915853758837091854776940473717462058059425535647187259474632921028938553304530681010273588763186807 : Int) * 1099511627776 < ((1707339493010 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 267110029323483836078953582730590751007605891326961012312338038109275403893638344033443614215739030697656631193227066712120968052147083498585685199548696639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G020082F03AtanPositive.lo) = N3.frac (1707339493010) 1099511627776 := root129_rdn_cert (1707339493010 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1707339493012 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4579251312842310814690789537222885106714262301259966103748461122407687546386126188623635301890404164194592012573003553248398808633476730712733292310524290449392412656621562249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2681887585552689523644266007864361275193037000215542482612670695874835889934686454010184092262757476280900243946739902200159262543441905448253889885973767865878453218101428223 rfl
  have hInt17 : (4579251312842310814690789537222885106714262301259966103748461122407687546386126188623635301890404164194592012573003553248398808633476730712733292310524290449392412656621562249 : Int) * 1099511627776 ≤ (1707339493012 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 267110013100944687050616590007622801038935819064654586232826497642971047246284852484153933913649578896333569783778965772044563878746245153489780619295070534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G020082F03AtanPositive.hi) = N3.frac (1707339493012) 1099511627776 := root129_rup_cert (1707339493012 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G020082F03AtanValue.lo = N3.frac (853669746505) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G020082F03AtanValue.hi = N3.frac (426834873253) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1707339493010 : Int) * 549755813888 = (853669746505 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G020082F03AtanPositive.lo) = q11EdgeS001G020082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1707339493012 : Int) * 274877906944 = (426834873253 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G020082F03AtanPositive.hi) = q11EdgeS001G020082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G020082F03 : EV := ⟨⟨((2605588660367 : Rat) / 549755813888), ((5211177320741 : Rat) / 1099511627776)⟩, ⟨((3903852016927 : Rat) / 2199023255552), ((3903852016929 : Rat) / 2199023255552)⟩, ⟨((853669746505 : Rat) / 549755813888), ((426834873253 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G020082F03AtU_exact : edge q11EdgeS001G020082F03U q11EdgeS001G020082Y = q11EdgeS001G020082F03 := by
  refine q11Edge082_exact q11EdgeS001G020082F03U q11EdgeS001G020082Y q11EdgeS001G020082F03LogArgument q11EdgeS001G020082F03AtanArgument q11EdgeS001G020082F03LogValue q11EdgeS001G020082F03AtanValue q11EdgeS001G020082F03
    q11EdgeS001G020082F03LogArgument_exact q11EdgeS001G020082F03AtanArgument_exact q11EdgeS001G020082F03LogValue_exact q11EdgeS001G020082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F03U = N3.frac (29568116297351797470741) (5010781627963400045000) := rfl
  have hBridge5 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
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
  have hInt17 : 0 < (5010781627963400045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5010781627963400044999 rfl
  have hInt18 : (0 : Int) * 5010781627963400045000 ≤ (29568116297351797470741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29568116297351797470741 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G020082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002156325592680009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002156325592680008 rfl
  have hInt22 : (0 : Int) * 1002156325592680009 ≤ (106339019370000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106339019370000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G020082F03LogValue.lo = N3.frac (3903852016927) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G020082F03LogValue.hi = N3.frac (3903852016929) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3903852016927 : Int) * (2199023255552 : Int) = (3903852016927 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F03LogValue.lo) = N3.frac (3903852016927) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3903852016929 : Int) * (2199023255552 : Int) = (3903852016929 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F03LogValue.hi) = N3.frac (3903852016929) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G020082F03AtanValue.lo = N3.frac (853669746505) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G020082F03AtanValue.hi = N3.frac (426834873253) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3903852016927 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1704828761375 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F03LogValue.lo) - (1 : Rat)) = N3.frac (1704828761375) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (88150602627073811571670746398720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29568116297351797470741 : Int) * (1704828761375 : Int) * (88150602627073811571670746398720 : Int) = (403268600667249728597385894667431 : Int) * 5010781627963400045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F03LogValue.lo) - (1 : Rat))) = N3.frac (403268600667249728597385894667431) (88150602627073811571670746398720) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4304228643900088455647985664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (106339019370000000 : Int) * (853669746505 : Int) * (4304228643900088455647985664 : Int) = (709206278977954568764453125 : Int) * 1002156325592680009 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G020082Y * q11EdgeS001G020082F03AtanValue.lo) = N3.frac (709206278977954568764453125) (4304228643900088455647985664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (88150602627073811571670746398720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4304228643900088455647985664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (88150602627073811571670746398720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((403268600667249728597385894667431 : Int) * 4304228643900088455647985664 + (709206278977954568764453125 : Int) * 88150602627073811571670746398720) * (88150602627073811571670746398720 : Int) = (417793145260718238165681894667431 : Int) * 88150602627073811571670746398720 * 4304228643900088455647985664 := rfl
  have hBridge57 : ((q11EdgeS001G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F03AtanValue.lo)) = N3.frac (417793145260718238165681894667431) (88150602627073811571670746398720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3903852016929 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1704828761377 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F03LogValue.hi) - (1 : Rat)) = N3.frac (1704828761377) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29568116297351797470741 : Int) * (1704828761377 : Int) * (11018825328384226446458843299840000 : Int) = (50408575083465352307267940428370357 : Int) * 5010781627963400045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F03LogValue.hi) - (1 : Rat))) = N3.frac (50408575083465352307267940428370357) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152114321950044227823992832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (106339019370000000 : Int) * (426834873253 : Int) * (2152114321950044227823992832 : Int) = (354603139489392671176640625 : Int) * 1002156325592680009 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G020082Y * q11EdgeS001G020082F03AtanValue.hi) = N3.frac (354603139489392671176640625) (2152114321950044227823992832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152114321950044227823992832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((50408575083465352307267940428370357 : Int) * 2152114321950044227823992832 + (354603139489392671176640625 : Int) * 11018825328384226446458843299840000) * (11018825328384226446458843299840000 : Int) = (52224143157651042783692340428370357 : Int) * 11018825328384226446458843299840000 * 2152114321950044227823992832 := rfl
  have hBridge77 : ((q11EdgeS001G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F03AtanValue.hi)) = N3.frac (52224143157651042783692340428370357) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (88150602627073811571670746398720 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5211177320734 : Int) * 88150602627073811571670746398720 ≤ (417793145260718238165681894667431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25122799923422552711164095102976 rfl
  have hInt80 : (417793145260718238165681894667431 : Int) * 1099511627776 < ((5211177320734 : Int)+1) * 88150602627073811571670746398720 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63027802703651258860506651295743 rfl
  have hBridge81 : (rdn ((q11EdgeS001G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F03AtanValue.lo))) = N3.frac (5211177320734) 1099511627776 := root129_rdn_cert (5211177320734 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11018825328384226446458843299840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5211177320741 : Int)-1) * 11018825328384226446458843299840000 < (52224143157651042783692340428370357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4386793146537404040912685374636031 rfl
  have hInt84 : (52224143157651042783692340428370357 : Int) * 1099511627776 ≤ (5211177320741 : Int) * 11018825328384226446458843299840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6632032181846822405546157925203968 rfl
  have hBridge85 : (rup ((q11EdgeS001G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F03AtanValue.hi))) = N3.frac (5211177320741) 1099511627776 := root129_rup_cert (5211177320741 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G020082F03.g.lo = N3.frac (2605588660367) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5211177320734 : Int) * 549755813888 = (2605588660367 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F03AtanValue.lo))) = q11EdgeS001G020082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G020082F03.g.hi = N3.frac (5211177320741) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5211177320741 : Int) * 1099511627776 = (5211177320741 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F03AtanValue.hi))) = q11EdgeS001G020082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G020082F03.l.lo = N3.frac (3903852016927) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3903852016927 : Int) * 2199023255552 = (3903852016927 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F03LogValue.lo) = q11EdgeS001G020082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G020082F03.l.hi = N3.frac (3903852016929) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3903852016929 : Int) * 2199023255552 = (3903852016929 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F03LogValue.hi) = q11EdgeS001G020082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G020082F03.a.lo = N3.frac (853669746505) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (853669746505 : Int) * 549755813888 = (853669746505 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G020082F03AtanValue.lo = q11EdgeS001G020082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G020082F03.a.hi = N3.frac (426834873253) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (426834873253 : Int) * 274877906944 = (426834873253 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G020082F03AtanValue.hi = q11EdgeS001G020082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G020082F03_exact : edge (q11EdgeS001G020082X + frequencyEdge 3) q11EdgeS001G020082Y = q11EdgeS001G020082F03 := by
  rw [q11EdgeS001G020082F03U_exact]
  exact q11EdgeS001G020082F03AtU_exact

end Li2Lean.P0.Q11Data
end
