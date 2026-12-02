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
def q11EdgeS001G020082P04U : Rat := ((8272294378507347279491 : Rat) / 5010781627963400045000)
def q11EdgeS001G020082P04LogArgument : Rat := ((68713553960698589859833889265202918869219081 : Rat) / 25107932523135541619802086076706002025000000)
def q11EdgeS001G020082P04AtanArgument : Rat := ((8272294378507347279491 : Rat) / 531695096850000000000)
theorem q11EdgeS001G020082P04U_exact : q11EdgeS001G020082X - pinnedEdge 4 = q11EdgeS001G020082P04U := by
  have hBridge1 : q11EdgeS001G020082X = N3.frac (12030380599479897313241) (5010781627963400045000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030380599479897313241 : Int) * 32 - (24 : Int) * 5010781627963400045000) * (5010781627963400045000 : Int) = (8272294378507347279491 : Int) * 5010781627963400045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G020082X - pinnedEdge 4) = N3.frac (8272294378507347279491) (5010781627963400045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G020082P04U = N3.frac (8272294378507347279491) (5010781627963400045000) := rfl
  have hInt9 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8272294378507347279491 : Int) * 5010781627963400045000 = (8272294378507347279491 : Int) * 5010781627963400045000 := rfl
  have hBridge12 : (q11EdgeS001G020082X - pinnedEdge 4) = q11EdgeS001G020082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G020082P04LogArgument_exact : q11EdgeS001G020082P04U ^ 2 + q11EdgeS001G020082Y ^ 2 = q11EdgeS001G020082P04LogArgument := by
  have hBridge1 : q11EdgeS001G020082P04U = N3.frac (8272294378507347279491) (5010781627963400045000) := rfl
  have hInt2 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8272294378507347279491 : Int) * (8272294378507347279491 : Int) * (25107932523135541619802086076706002025000000 : Int) = (68430854284684258979911389265202918869219081 : Int) * 5010781627963400045000 * 5010781627963400045000 := rfl
  have hBridge6 : (q11EdgeS001G020082P04U * q11EdgeS001G020082P04U) = N3.frac (68430854284684258979911389265202918869219081) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P04U ^ 2) = (q11EdgeS001G020082P04U * q11EdgeS001G020082P04U) := pow_two q11EdgeS001G020082P04U
  have hBridge8 : (q11EdgeS001G020082P04U ^ 2) = N3.frac (68430854284684258979911389265202918869219081) (25107932523135541619802086076706002025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68430854284684258979911389265202918869219081 : Int) * 1004317300925421664792083443068240081 + (11307987040573235196900000000000000 : Int) * 25107932523135541619802086076706002025000000) * (25107932523135541619802086076706002025000000 : Int) = (68713553960698589859833889265202918869219081 : Int) * 25107932523135541619802086076706002025000000 * 1004317300925421664792083443068240081 := rfl
  have hBridge21 : ((q11EdgeS001G020082P04U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = N3.frac (68713553960698589859833889265202918869219081) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G020082P04LogArgument = N3.frac (68713553960698589859833889265202918869219081) (25107932523135541619802086076706002025000000) := rfl
  have hInt23 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68713553960698589859833889265202918869219081 : Int) * 25107932523135541619802086076706002025000000 = (68713553960698589859833889265202918869219081 : Int) * 25107932523135541619802086076706002025000000 := rfl
  have hBridge26 : ((q11EdgeS001G020082P04U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = q11EdgeS001G020082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G020082P04AtanArgument_exact : q11EdgeS001G020082P04U / q11EdgeS001G020082Y = q11EdgeS001G020082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G020082P04U = N3.frac (8272294378507347279491) (5010781627963400045000) := rfl
  have hBridge2 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (106339019370000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8272294378507347279491 : Int) * 1002156325592680009 * (531695096850000000000 : Int) = (8272294378507347279491 : Int) * 5010781627963400045000 * (106339019370000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G020082P04U / q11EdgeS001G020082Y) = N3.frac (8272294378507347279491) (531695096850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G020082P04AtanArgument = N3.frac (8272294378507347279491) (531695096850000000000) := rfl
  have hInt10 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8272294378507347279491 : Int) * 531695096850000000000 = (8272294378507347279491 : Int) * 531695096850000000000 := rfl
  have hBridge13 : (q11EdgeS001G020082P04U / q11EdgeS001G020082Y) = q11EdgeS001G020082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G020082P04LogK : Int := 2
def q11EdgeS001G020082P04LogDown : Rat := ((376132879001 : Rat) / 549755813888)
def q11EdgeS001G020082P04LogUp : Rat := ((752265758003 : Rat) / 1099511627776)
def q11EdgeS001G020082P04LogY : Rat := ((-173622934887 : Rat) / 925888692889)
theorem q11EdgeS001G020082P04LogK_exact : logRed q11EdgeS001G020082P04LogArgument = q11EdgeS001G020082P04LogK := by
  have hBridge1 : q11EdgeS001G020082P04LogArgument = N3.frac (68713553960698589859833889265202918869219081) (25107932523135541619802086076706002025000000) := rfl
  have hInt2 : (25107932523135541619802086076706002025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1170638423979385751047197694130810003324679 : Int) * 68713553960698589859833889265202918869219081 + (3203717647418995327265758649962539250472497 : Int) * 25107932523135541619802086076706002025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G020082P04LogArgument.num = (68713553960698589859833889265202918869219081 : Int) ∧ q11EdgeS001G020082P04LogArgument.den = (25107932523135541619802086076706002025000000 : Nat) := N3.canonical hInt2 (-1170638423979385751047197694130810003324679) (3203717647418995327265758649962539250472497) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68713553960698589859833889265202918869219081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68713553960698589859833889265202918869219081 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68713553960698589859833889265202918869219081 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25107932523135541619802086076706002025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25107932523135541619802086076706002025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25107932523135541619802086076706002025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50215865046271083239604172153412004050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68713553960698589859833889265202918869219081 : Int) * 1 * (50215865046271083239604172153412004050000000 : Int) = (68713553960698589859833889265202918869219081 : Int) * 25107932523135541619802086076706002025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G020082P04LogArgument / pow2z (1 : Int)) = N3.frac (68713553960698589859833889265202918869219081) (50215865046271083239604172153412004050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50215865046271083239604172153412004050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50215865046271083239604172153412004049999999 rfl
  have hInt41 : (4 : Int) * 50215865046271083239604172153412004050000000 < (68713553960698589859833889265202918869219081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5277201697011436621084979181960740407657242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G020082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G020082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G020082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68713553960698589859833889265202918869219081 : Int) - (Nat.log2 25107932523135541619802086076706002025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G020082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G020082P04LogDown_exact : rdn (q11EdgeS001G020082P04LogArgument / pow2z q11EdgeS001G020082P04LogK) = q11EdgeS001G020082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G020082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G020082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P04LogArgument = N3.frac (68713553960698589859833889265202918869219081) (25107932523135541619802086076706002025000000) := rfl
  have hInt10 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100431730092542166479208344306824008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68713553960698589859833889265202918869219081 : Int) * 1 * (100431730092542166479208344306824008100000000 : Int) = (68713553960698589859833889265202918869219081 : Int) * 25107932523135541619802086076706002025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P04LogArgument / pow2z q11EdgeS001G020082P04LogK) = N3.frac (68713553960698589859833889265202918869219081) (100431730092542166479208344306824008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100431730092542166479208344306824008100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (752265758002 : Int) * 100431730092542166479208344306824008100000000 ≤ (68713553960698589859833889265202918869219081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83211993264826564095830166283249196068793856 rfl
  have hInt18 : (68713553960698589859833889265202918869219081 : Int) * 1099511627776 < ((752265758002 : Int)+1) * 100431730092542166479208344306824008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17219736827715602383378178023574812031206143 rfl
  have hBridge19 : (rdn (q11EdgeS001G020082P04LogArgument / pow2z q11EdgeS001G020082P04LogK)) = N3.frac (752265758002) 1099511627776 := root129_rdn_cert (752265758002 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082P04LogDown = N3.frac (376132879001) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752265758002 : Int) * 549755813888 = (376132879001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G020082P04LogArgument / pow2z q11EdgeS001G020082P04LogK)) = q11EdgeS001G020082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082P04LogUp_exact : rup (q11EdgeS001G020082P04LogArgument / pow2z q11EdgeS001G020082P04LogK) = q11EdgeS001G020082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G020082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G020082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P04LogArgument = N3.frac (68713553960698589859833889265202918869219081) (25107932523135541619802086076706002025000000) := rfl
  have hInt10 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100431730092542166479208344306824008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68713553960698589859833889265202918869219081 : Int) * 1 * (100431730092542166479208344306824008100000000 : Int) = (68713553960698589859833889265202918869219081 : Int) * 25107932523135541619802086076706002025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P04LogArgument / pow2z q11EdgeS001G020082P04LogK) = N3.frac (68713553960698589859833889265202918869219081) (100431730092542166479208344306824008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100431730092542166479208344306824008100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((752265758003 : Int)-1) * 100431730092542166479208344306824008100000000 < (68713553960698589859833889265202918869219081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83211993264826564095830166283249196068793855 rfl
  have hInt18 : (68713553960698589859833889265202918869219081 : Int) * 1099511627776 ≤ (752265758003 : Int) * 100431730092542166479208344306824008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17219736827715602383378178023574812031206144 rfl
  have hBridge19 : (rup (q11EdgeS001G020082P04LogArgument / pow2z q11EdgeS001G020082P04LogK)) = N3.frac (752265758003) 1099511627776 := root129_rup_cert (752265758003 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082P04LogUp = N3.frac (752265758003) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752265758003 : Int) * 1099511627776 = (752265758003 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G020082P04LogArgument / pow2z q11EdgeS001G020082P04LogK)) = q11EdgeS001G020082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082P04LogY_exact : logCoordinate q11EdgeS001G020082P04LogDown = q11EdgeS001G020082P04LogY := by
  have hBridge1 : q11EdgeS001G020082P04LogDown = N3.frac (376132879001) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((376132879001 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-173622934887 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G020082P04LogDown - (1 : Rat)) = N3.frac (-173622934887) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((376132879001 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (925888692889 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G020082P04LogDown + (1 : Rat)) = N3.frac (925888692889) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-173622934887 : Int) * 549755813888 * (925888692889 : Int) = (-173622934887 : Int) * 549755813888 * (925888692889 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G020082P04LogDown - (1 : Rat)) / (q11EdgeS001G020082P04LogDown + (1 : Rat))) = N3.frac (-173622934887) (925888692889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G020082P04LogDown = ((q11EdgeS001G020082P04LogDown - (1 : Rat)) / (q11EdgeS001G020082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G020082P04LogDown = N3.frac (-173622934887) (925888692889) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G020082P04LogY = N3.frac (-173622934887) (925888692889) := rfl
  have hInt23 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-173622934887 : Int) * 925888692889 = (-173622934887 : Int) * 925888692889 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G020082P04LogDown = q11EdgeS001G020082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G020082P04LogH0 : Rat := ((180392429191957161112582218533448036788765018344007411528494560633132546191926426521540262840408785686303449545929894336332 : Rat) / 178257796602369175932596935513566596210635967996231400934476208493108841308252485171410744468240513379193429209352410206385)
def q11EdgeS001G020082P04LogH1 : Rat := ((212437021602504867041647667200756986829972006754481511955805430785514433372484337677946058952878689 : Rat) / 623809849746290646872174874277868867209706402055305713033895396958144403778537983069643522206191555)
def q11EdgeS001G020082P04LogH2 : Rat := ((49764100607796155587805520778273585268881316259622829533134085917013746272 : Rat) / 242556776420040796337440399993049384757735267298492763440817584542010251985)
def q11EdgeS001G020082P04LogH3 : Rat := ((8311484505891928080681526796924796042982035263575 : Rat) / 56588195724588109430325848234004699052213231978157)
def q11EdgeS001G020082P04LogH4 : Rat := ((9701272899485689526154452 : Rat) / 84869717290350394957465779)
def q11EdgeS001G020082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082P04LogP1 : Rat := ((30144923518775441702769 : Rat) / 857269871619700959166321)
def q11EdgeS001G020082P04LogP2 : Rat := ((908716413952820757969879697477077286142267361 : Rat) / 734911632786858564030205821220840247431340675041)
def q11EdgeS001G020082P04LogP3 : Rat := ((27393186798863666412734527226698285089159358268564269247596292022609 : Rat) / 630017601091015055421923116865063337033078616359721463482643076732494161)
def q11EdgeS001G020082P04LogP4 : Rat := ((825765520987274292736527878284085707412697775387180735894916424912210082964764494005904321 : Rat) / 540095108005446447508376514526293391523555326454810141154887789574150998942457128198825560351681)
def q11EdgeS001G020082P04LogP5 : Rat := ((24892638474603140427512478199288250073134150299965744409553426642077271286906130478763202936031732418615934764849 : Rat) / 463007263902257599824927105230043107040612903886315327102535606475607380021435026419248686930494839945956958985330935601)
def q11EdgeS001G020082P04LogP6 : Rat := ((750386682997438643555136860282811759200537938906949557535093523627557655256133867277637117491706647458075259672958938987073132167166881 : Rat) / 396922177684477374751887830100995425173778745988930407222739717105366561501224910444701135242568539786030448718934809985563332570706167899093921)
theorem q11EdgeS001G020082P04LogH6_exact : hsum (q11EdgeS001G020082P04LogY ^ 2) 6 0 = q11EdgeS001G020082P04LogH6 := by
  have hBridge1 : q11EdgeS001G020082P04LogY = N3.frac (-173622934887) (925888692889) := rfl
  have hInt2 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173622934887 : Int) * (-173622934887 : Int) * (857269871619700959166321 : Int) = (30144923518775441702769 : Int) * 925888692889 * 925888692889 := rfl
  have hBridge6 : (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) = N3.frac (30144923518775441702769) (857269871619700959166321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P04LogY ^ 2) = (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) := pow_two q11EdgeS001G020082P04LogY
  have hBridge8 : (q11EdgeS001G020082P04LogY ^ 2) = N3.frac (30144923518775441702769) (857269871619700959166321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G020082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G020082P04LogH5_exact : hsum (q11EdgeS001G020082P04LogY ^ 2) 5 1 = q11EdgeS001G020082P04LogH5 := by
  have hBridge1 : q11EdgeS001G020082P04LogY = N3.frac (-173622934887) (925888692889) := rfl
  have hInt2 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173622934887 : Int) * (-173622934887 : Int) * (857269871619700959166321 : Int) = (30144923518775441702769 : Int) * 925888692889 * 925888692889 := rfl
  have hBridge6 : (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) = N3.frac (30144923518775441702769) (857269871619700959166321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P04LogY ^ 2) = (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) := pow_two q11EdgeS001G020082P04LogY
  have hBridge8 : (q11EdgeS001G020082P04LogY ^ 2) = N3.frac (30144923518775441702769) (857269871619700959166321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30144923518775441702769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 857269871619700959166321 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G020082P04LogY ^ 2) * q11EdgeS001G020082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082P04LogY ^ 2) * q11EdgeS001G020082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082P04LogY ^ 2) * q11EdgeS001G020082P04LogH6)) = q11EdgeS001G020082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P04LogY ^ 2) 5 0 q11EdgeS001G020082P04LogH6 q11EdgeS001G020082P04LogH5 q11EdgeS001G020082P04LogH6_exact hBridge32
theorem q11EdgeS001G020082P04LogH4_exact : hsum (q11EdgeS001G020082P04LogY ^ 2) 4 2 = q11EdgeS001G020082P04LogH4 := by
  have hBridge1 : q11EdgeS001G020082P04LogY = N3.frac (-173622934887) (925888692889) := rfl
  have hInt2 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173622934887 : Int) * (-173622934887 : Int) * (857269871619700959166321 : Int) = (30144923518775441702769 : Int) * 925888692889 * 925888692889 := rfl
  have hBridge6 : (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) = N3.frac (30144923518775441702769) (857269871619700959166321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P04LogY ^ 2) = (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) := pow_two q11EdgeS001G020082P04LogY
  have hBridge8 : (q11EdgeS001G020082P04LogY ^ 2) = N3.frac (30144923518775441702769) (857269871619700959166321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P04LogH4 = N3.frac (9701272899485689526154452) (84869717290350394957465779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9429968587816710550829531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30144923518775441702769 : Int) * (1 : Int) * (9429968587816710550829531 : Int) = (30144923518775441702769 : Int) * 857269871619700959166321 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G020082P04LogY ^ 2) * q11EdgeS001G020082P04LogH5) = N3.frac (30144923518775441702769) (9429968587816710550829531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9429968587816710550829531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84869717290350394957465779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9429968587816710550829531 + (30144923518775441702769 : Int) * 9) * (84869717290350394957465779 : Int) = (9701272899485689526154452 : Int) * 9 * 9429968587816710550829531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082P04LogY ^ 2) * q11EdgeS001G020082P04LogH5)) = N3.frac (9701272899485689526154452) (84869717290350394957465779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84869717290350394957465779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84869717290350394957465779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9701272899485689526154452 : Int) * 84869717290350394957465779 = (9701272899485689526154452 : Int) * 84869717290350394957465779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082P04LogY ^ 2) * q11EdgeS001G020082P04LogH5)) = q11EdgeS001G020082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P04LogY ^ 2) 4 1 q11EdgeS001G020082P04LogH5 q11EdgeS001G020082P04LogH4 q11EdgeS001G020082P04LogH5_exact hBridge32
theorem q11EdgeS001G020082P04LogH3_exact : hsum (q11EdgeS001G020082P04LogY ^ 2) 3 3 = q11EdgeS001G020082P04LogH3 := by
  have hBridge1 : q11EdgeS001G020082P04LogY = N3.frac (-173622934887) (925888692889) := rfl
  have hInt2 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173622934887 : Int) * (-173622934887 : Int) * (857269871619700959166321 : Int) = (30144923518775441702769 : Int) * 925888692889 * 925888692889 := rfl
  have hBridge6 : (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) = N3.frac (30144923518775441702769) (857269871619700959166321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P04LogY ^ 2) = (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) := pow_two q11EdgeS001G020082P04LogY
  have hBridge8 : (q11EdgeS001G020082P04LogY ^ 2) = N3.frac (30144923518775441702769) (857269871619700959166321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P04LogH3 = N3.frac (8311484505891928080681526796924796042982035263575) (56588195724588109430325848234004699052213231978157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P04LogH4 = N3.frac (9701272899485689526154452) (84869717290350394957465779) := rfl
  have hInt19 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84869717290350394957465779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8084027960655444204332264033429242721744747425451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30144923518775441702769 : Int) * (9701272899485689526154452 : Int) * (8084027960655444204332264033429242721744747425451 : Int) = (32493792176640553764180394785079045891041119732 : Int) * 857269871619700959166321 * 84869717290350394957465779 := rfl
  have hBridge23 : ((q11EdgeS001G020082P04LogY ^ 2) * q11EdgeS001G020082P04LogH4) = N3.frac (32493792176640553764180394785079045891041119732) (8084027960655444204332264033429242721744747425451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8084027960655444204332264033429242721744747425451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56588195724588109430325848234004699052213231978157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8084027960655444204332264033429242721744747425451 + (32493792176640553764180394785079045891041119732 : Int) * 7) * (56588195724588109430325848234004699052213231978157 : Int) = (8311484505891928080681526796924796042982035263575 : Int) * 7 * 8084027960655444204332264033429242721744747425451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082P04LogY ^ 2) * q11EdgeS001G020082P04LogH4)) = N3.frac (8311484505891928080681526796924796042982035263575) (56588195724588109430325848234004699052213231978157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56588195724588109430325848234004699052213231978157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56588195724588109430325848234004699052213231978157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8311484505891928080681526796924796042982035263575 : Int) * 56588195724588109430325848234004699052213231978157 = (8311484505891928080681526796924796042982035263575 : Int) * 56588195724588109430325848234004699052213231978157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082P04LogY ^ 2) * q11EdgeS001G020082P04LogH4)) = q11EdgeS001G020082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P04LogY ^ 2) 3 2 q11EdgeS001G020082P04LogH4 q11EdgeS001G020082P04LogH3 q11EdgeS001G020082P04LogH4_exact hBridge32
theorem q11EdgeS001G020082P04LogH2_exact : hsum (q11EdgeS001G020082P04LogY ^ 2) 2 4 = q11EdgeS001G020082P04LogH2 := by
  have hBridge1 : q11EdgeS001G020082P04LogY = N3.frac (-173622934887) (925888692889) := rfl
  have hInt2 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173622934887 : Int) * (-173622934887 : Int) * (857269871619700959166321 : Int) = (30144923518775441702769 : Int) * 925888692889 * 925888692889 := rfl
  have hBridge6 : (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) = N3.frac (30144923518775441702769) (857269871619700959166321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P04LogY ^ 2) = (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) := pow_two q11EdgeS001G020082P04LogY
  have hBridge8 : (q11EdgeS001G020082P04LogY ^ 2) = N3.frac (30144923518775441702769) (857269871619700959166321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P04LogH2 = N3.frac (49764100607796155587805520778273585268881316259622829533134085917013746272) (242556776420040796337440399993049384757735267298492763440817584542010251985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P04LogH3 = N3.frac (8311484505891928080681526796924796042982035263575) (56588195724588109430325848234004699052213231978157) := rfl
  have hInt19 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56588195724588109430325848234004699052213231978157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48511355284008159267488079998609876951547053459698552688163516908402050397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30144923518775441702769 : Int) * (8311484505891928080681526796924796042982035263575 : Int) * (48511355284008159267488079998609876951547053459698552688163516908402050397 : Int) = (250549064757599264063488155932741663466852559984855368994113801722339175 : Int) * 857269871619700959166321 * 56588195724588109430325848234004699052213231978157 := rfl
  have hBridge23 : ((q11EdgeS001G020082P04LogY ^ 2) * q11EdgeS001G020082P04LogH3) = N3.frac (250549064757599264063488155932741663466852559984855368994113801722339175) (48511355284008159267488079998609876951547053459698552688163516908402050397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48511355284008159267488079998609876951547053459698552688163516908402050397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (242556776420040796337440399993049384757735267298492763440817584542010251985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48511355284008159267488079998609876951547053459698552688163516908402050397 + (250549064757599264063488155932741663466852559984855368994113801722339175 : Int) * 5) * (242556776420040796337440399993049384757735267298492763440817584542010251985 : Int) = (49764100607796155587805520778273585268881316259622829533134085917013746272 : Int) * 5 * 48511355284008159267488079998609876951547053459698552688163516908402050397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082P04LogY ^ 2) * q11EdgeS001G020082P04LogH3)) = N3.frac (49764100607796155587805520778273585268881316259622829533134085917013746272) (242556776420040796337440399993049384757735267298492763440817584542010251985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (242556776420040796337440399993049384757735267298492763440817584542010251985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (242556776420040796337440399993049384757735267298492763440817584542010251985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49764100607796155587805520778273585268881316259622829533134085917013746272 : Int) * 242556776420040796337440399993049384757735267298492763440817584542010251985 = (49764100607796155587805520778273585268881316259622829533134085917013746272 : Int) * 242556776420040796337440399993049384757735267298492763440817584542010251985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082P04LogY ^ 2) * q11EdgeS001G020082P04LogH3)) = q11EdgeS001G020082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P04LogY ^ 2) 2 3 q11EdgeS001G020082P04LogH3 q11EdgeS001G020082P04LogH2 q11EdgeS001G020082P04LogH3_exact hBridge32
theorem q11EdgeS001G020082P04LogH1_exact : hsum (q11EdgeS001G020082P04LogY ^ 2) 1 5 = q11EdgeS001G020082P04LogH1 := by
  have hBridge1 : q11EdgeS001G020082P04LogY = N3.frac (-173622934887) (925888692889) := rfl
  have hInt2 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173622934887 : Int) * (-173622934887 : Int) * (857269871619700959166321 : Int) = (30144923518775441702769 : Int) * 925888692889 * 925888692889 := rfl
  have hBridge6 : (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) = N3.frac (30144923518775441702769) (857269871619700959166321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P04LogY ^ 2) = (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) := pow_two q11EdgeS001G020082P04LogY
  have hBridge8 : (q11EdgeS001G020082P04LogY ^ 2) = N3.frac (30144923518775441702769) (857269871619700959166321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P04LogH1 = N3.frac (212437021602504867041647667200756986829972006754481511955805430785514433372484337677946058952878689) (623809849746290646872174874277868867209706402055305713033895396958144403778537983069643522206191555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P04LogH2 = N3.frac (49764100607796155587805520778273585268881316259622829533134085917013746272) (242556776420040796337440399993049384757735267298492763440817584542010251985) := rfl
  have hInt19 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (242556776420040796337440399993049384757735267298492763440817584542010251985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (207936616582096882290724958092622955736568800685101904344631798986048134592845994356547840735397185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30144923518775441702769 : Int) * (49764100607796155587805520778273585268881316259622829533134085917013746272 : Int) * (207936616582096882290724958092622955736568800685101904344631798986048134592845994356547840735397185 : Int) = (1500135006802661583640903036044677031134402023126535870391210599822099593212781107132739405827168 : Int) * 857269871619700959166321 * 242556776420040796337440399993049384757735267298492763440817584542010251985 := rfl
  have hBridge23 : ((q11EdgeS001G020082P04LogY ^ 2) * q11EdgeS001G020082P04LogH2) = N3.frac (1500135006802661583640903036044677031134402023126535870391210599822099593212781107132739405827168) (207936616582096882290724958092622955736568800685101904344631798986048134592845994356547840735397185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (207936616582096882290724958092622955736568800685101904344631798986048134592845994356547840735397185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (623809849746290646872174874277868867209706402055305713033895396958144403778537983069643522206191555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 207936616582096882290724958092622955736568800685101904344631798986048134592845994356547840735397185 + (1500135006802661583640903036044677031134402023126535870391210599822099593212781107132739405827168 : Int) * 3) * (623809849746290646872174874277868867209706402055305713033895396958144403778537983069643522206191555 : Int) = (212437021602504867041647667200756986829972006754481511955805430785514433372484337677946058952878689 : Int) * 3 * 207936616582096882290724958092622955736568800685101904344631798986048134592845994356547840735397185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082P04LogY ^ 2) * q11EdgeS001G020082P04LogH2)) = N3.frac (212437021602504867041647667200756986829972006754481511955805430785514433372484337677946058952878689) (623809849746290646872174874277868867209706402055305713033895396958144403778537983069643522206191555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (623809849746290646872174874277868867209706402055305713033895396958144403778537983069643522206191555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (623809849746290646872174874277868867209706402055305713033895396958144403778537983069643522206191555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (212437021602504867041647667200756986829972006754481511955805430785514433372484337677946058952878689 : Int) * 623809849746290646872174874277868867209706402055305713033895396958144403778537983069643522206191555 = (212437021602504867041647667200756986829972006754481511955805430785514433372484337677946058952878689 : Int) * 623809849746290646872174874277868867209706402055305713033895396958144403778537983069643522206191555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082P04LogY ^ 2) * q11EdgeS001G020082P04LogH2)) = q11EdgeS001G020082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P04LogY ^ 2) 1 4 q11EdgeS001G020082P04LogH2 q11EdgeS001G020082P04LogH1 q11EdgeS001G020082P04LogH2_exact hBridge32
theorem q11EdgeS001G020082P04LogH0_exact : hsum (q11EdgeS001G020082P04LogY ^ 2) 0 6 = q11EdgeS001G020082P04LogH0 := by
  have hBridge1 : q11EdgeS001G020082P04LogY = N3.frac (-173622934887) (925888692889) := rfl
  have hInt2 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173622934887 : Int) * (-173622934887 : Int) * (857269871619700959166321 : Int) = (30144923518775441702769 : Int) * 925888692889 * 925888692889 := rfl
  have hBridge6 : (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) = N3.frac (30144923518775441702769) (857269871619700959166321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P04LogY ^ 2) = (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) := pow_two q11EdgeS001G020082P04LogY
  have hBridge8 : (q11EdgeS001G020082P04LogY ^ 2) = N3.frac (30144923518775441702769) (857269871619700959166321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P04LogH0 = N3.frac (180392429191957161112582218533448036788765018344007411528494560633132546191926426521540262840408785686303449545929894336332) (178257796602369175932596935513566596210635967996231400934476208493108841308252485171410744468240513379193429209352410206385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P04LogH1 = N3.frac (212437021602504867041647667200756986829972006754481511955805430785514433372484337677946058952878689) (623809849746290646872174874277868867209706402055305713033895396958144403778537983069643522206191555) := rfl
  have hInt19 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (623809849746290646872174874277868867209706402055305713033895396958144403778537983069643522206191555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (178257796602369175932596935513566596210635967996231400934476208493108841308252485171410744468240513379193429209352410206385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30144923518775441702769 : Int) * (212437021602504867041647667200756986829972006754481511955805430785514433372484337677946058952878689 : Int) * (178257796602369175932596935513566596210635967996231400934476208493108841308252485171410744468240513379193429209352410206385 : Int) = (2134632589587985179985283019881440578129050347776010594018352140023704883673941350129518372168272307110020336577484129947 : Int) * 857269871619700959166321 * 623809849746290646872174874277868867209706402055305713033895396958144403778537983069643522206191555 := rfl
  have hBridge23 : ((q11EdgeS001G020082P04LogY ^ 2) * q11EdgeS001G020082P04LogH1) = N3.frac (2134632589587985179985283019881440578129050347776010594018352140023704883673941350129518372168272307110020336577484129947) (178257796602369175932596935513566596210635967996231400934476208493108841308252485171410744468240513379193429209352410206385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (178257796602369175932596935513566596210635967996231400934476208493108841308252485171410744468240513379193429209352410206385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (178257796602369175932596935513566596210635967996231400934476208493108841308252485171410744468240513379193429209352410206385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 178257796602369175932596935513566596210635967996231400934476208493108841308252485171410744468240513379193429209352410206385 + (2134632589587985179985283019881440578129050347776010594018352140023704883673941350129518372168272307110020336577484129947 : Int) * 1) * (178257796602369175932596935513566596210635967996231400934476208493108841308252485171410744468240513379193429209352410206385 : Int) = (180392429191957161112582218533448036788765018344007411528494560633132546191926426521540262840408785686303449545929894336332 : Int) * 1 * 178257796602369175932596935513566596210635967996231400934476208493108841308252485171410744468240513379193429209352410206385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082P04LogY ^ 2) * q11EdgeS001G020082P04LogH1)) = N3.frac (180392429191957161112582218533448036788765018344007411528494560633132546191926426521540262840408785686303449545929894336332) (178257796602369175932596935513566596210635967996231400934476208493108841308252485171410744468240513379193429209352410206385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (178257796602369175932596935513566596210635967996231400934476208493108841308252485171410744468240513379193429209352410206385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178257796602369175932596935513566596210635967996231400934476208493108841308252485171410744468240513379193429209352410206385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (180392429191957161112582218533448036788765018344007411528494560633132546191926426521540262840408785686303449545929894336332 : Int) * 178257796602369175932596935513566596210635967996231400934476208493108841308252485171410744468240513379193429209352410206385 = (180392429191957161112582218533448036788765018344007411528494560633132546191926426521540262840408785686303449545929894336332 : Int) * 178257796602369175932596935513566596210635967996231400934476208493108841308252485171410744468240513379193429209352410206385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082P04LogY ^ 2) * q11EdgeS001G020082P04LogH1)) = q11EdgeS001G020082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P04LogY ^ 2) 0 5 q11EdgeS001G020082P04LogH1 q11EdgeS001G020082P04LogH0 q11EdgeS001G020082P04LogH1_exact hBridge32
theorem q11EdgeS001G020082P04LogP0_exact : (q11EdgeS001G020082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G020082P04LogP0 := by
  have hBridge1 : q11EdgeS001G020082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G020082P04LogP1_exact : (q11EdgeS001G020082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G020082P04LogP1 := by
  have hBridge1 : q11EdgeS001G020082P04LogP1 = N3.frac (30144923518775441702769) (857269871619700959166321) := rfl
  have hBridge2 : q11EdgeS001G020082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082P04LogY = N3.frac (-173622934887) (925888692889) := rfl
  have hInt4 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173622934887 : Int) * (-173622934887 : Int) * (857269871619700959166321 : Int) = (30144923518775441702769 : Int) * 925888692889 * 925888692889 := rfl
  have hBridge8 : (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) = N3.frac (30144923518775441702769) (857269871619700959166321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P04LogY ^ 2) = (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) := pow_two q11EdgeS001G020082P04LogY
  have hBridge10 : (q11EdgeS001G020082P04LogY ^ 2) = N3.frac (30144923518775441702769) (857269871619700959166321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30144923518775441702769 : Int) * (857269871619700959166321 : Int) = (30144923518775441702769 : Int) * 1 * 857269871619700959166321 := rfl
  have hBridge15 : (q11EdgeS001G020082P04LogP0 * (q11EdgeS001G020082P04LogY ^ 2)) = N3.frac (30144923518775441702769) (857269871619700959166321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30144923518775441702769 : Int) * 857269871619700959166321 = (30144923518775441702769 : Int) * 857269871619700959166321 := rfl
  have hBridge19 : (q11EdgeS001G020082P04LogP0 * (q11EdgeS001G020082P04LogY ^ 2)) = q11EdgeS001G020082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P04LogY ^ 2) 0 q11EdgeS001G020082P04LogP0 q11EdgeS001G020082P04LogP1 q11EdgeS001G020082P04LogP0_exact hBridge19
theorem q11EdgeS001G020082P04LogP2_exact : (q11EdgeS001G020082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G020082P04LogP2 := by
  have hBridge1 : q11EdgeS001G020082P04LogP2 = N3.frac (908716413952820757969879697477077286142267361) (734911632786858564030205821220840247431340675041) := rfl
  have hBridge2 : q11EdgeS001G020082P04LogP1 = N3.frac (30144923518775441702769) (857269871619700959166321) := rfl
  have hBridge3 : q11EdgeS001G020082P04LogY = N3.frac (-173622934887) (925888692889) := rfl
  have hInt4 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173622934887 : Int) * (-173622934887 : Int) * (857269871619700959166321 : Int) = (30144923518775441702769 : Int) * 925888692889 * 925888692889 := rfl
  have hBridge8 : (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) = N3.frac (30144923518775441702769) (857269871619700959166321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P04LogY ^ 2) = (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) := pow_two q11EdgeS001G020082P04LogY
  have hBridge10 : (q11EdgeS001G020082P04LogY ^ 2) = N3.frac (30144923518775441702769) (857269871619700959166321) := hBridge9.trans hBridge8
  have hInt11 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (734911632786858564030205821220840247431340675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30144923518775441702769 : Int) * (30144923518775441702769 : Int) * (734911632786858564030205821220840247431340675041 : Int) = (908716413952820757969879697477077286142267361 : Int) * 857269871619700959166321 * 857269871619700959166321 := rfl
  have hBridge15 : (q11EdgeS001G020082P04LogP1 * (q11EdgeS001G020082P04LogY ^ 2)) = N3.frac (908716413952820757969879697477077286142267361) (734911632786858564030205821220840247431340675041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (734911632786858564030205821220840247431340675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (734911632786858564030205821220840247431340675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (908716413952820757969879697477077286142267361 : Int) * 734911632786858564030205821220840247431340675041 = (908716413952820757969879697477077286142267361 : Int) * 734911632786858564030205821220840247431340675041 := rfl
  have hBridge19 : (q11EdgeS001G020082P04LogP1 * (q11EdgeS001G020082P04LogY ^ 2)) = q11EdgeS001G020082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P04LogY ^ 2) 1 q11EdgeS001G020082P04LogP1 q11EdgeS001G020082P04LogP2 q11EdgeS001G020082P04LogP1_exact hBridge19
theorem q11EdgeS001G020082P04LogP3_exact : (q11EdgeS001G020082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G020082P04LogP3 := by
  have hBridge1 : q11EdgeS001G020082P04LogP3 = N3.frac (27393186798863666412734527226698285089159358268564269247596292022609) (630017601091015055421923116865063337033078616359721463482643076732494161) := rfl
  have hBridge2 : q11EdgeS001G020082P04LogP2 = N3.frac (908716413952820757969879697477077286142267361) (734911632786858564030205821220840247431340675041) := rfl
  have hBridge3 : q11EdgeS001G020082P04LogY = N3.frac (-173622934887) (925888692889) := rfl
  have hInt4 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173622934887 : Int) * (-173622934887 : Int) * (857269871619700959166321 : Int) = (30144923518775441702769 : Int) * 925888692889 * 925888692889 := rfl
  have hBridge8 : (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) = N3.frac (30144923518775441702769) (857269871619700959166321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P04LogY ^ 2) = (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) := pow_two q11EdgeS001G020082P04LogY
  have hBridge10 : (q11EdgeS001G020082P04LogY ^ 2) = N3.frac (30144923518775441702769) (857269871619700959166321) := hBridge9.trans hBridge8
  have hInt11 : (734911632786858564030205821220840247431340675041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (630017601091015055421923116865063337033078616359721463482643076732494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (908716413952820757969879697477077286142267361 : Int) * (30144923518775441702769 : Int) * (630017601091015055421923116865063337033078616359721463482643076732494161 : Int) = (27393186798863666412734527226698285089159358268564269247596292022609 : Int) * 734911632786858564030205821220840247431340675041 * 857269871619700959166321 := rfl
  have hBridge15 : (q11EdgeS001G020082P04LogP2 * (q11EdgeS001G020082P04LogY ^ 2)) = N3.frac (27393186798863666412734527226698285089159358268564269247596292022609) (630017601091015055421923116865063337033078616359721463482643076732494161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (630017601091015055421923116865063337033078616359721463482643076732494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (630017601091015055421923116865063337033078616359721463482643076732494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27393186798863666412734527226698285089159358268564269247596292022609 : Int) * 630017601091015055421923116865063337033078616359721463482643076732494161 = (27393186798863666412734527226698285089159358268564269247596292022609 : Int) * 630017601091015055421923116865063337033078616359721463482643076732494161 := rfl
  have hBridge19 : (q11EdgeS001G020082P04LogP2 * (q11EdgeS001G020082P04LogY ^ 2)) = q11EdgeS001G020082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P04LogY ^ 2) 2 q11EdgeS001G020082P04LogP2 q11EdgeS001G020082P04LogP3 q11EdgeS001G020082P04LogP2_exact hBridge19
theorem q11EdgeS001G020082P04LogP4_exact : (q11EdgeS001G020082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G020082P04LogP4 := by
  have hBridge1 : q11EdgeS001G020082P04LogP4 = N3.frac (825765520987274292736527878284085707412697775387180735894916424912210082964764494005904321) (540095108005446447508376514526293391523555326454810141154887789574150998942457128198825560351681) := rfl
  have hBridge2 : q11EdgeS001G020082P04LogP3 = N3.frac (27393186798863666412734527226698285089159358268564269247596292022609) (630017601091015055421923116865063337033078616359721463482643076732494161) := rfl
  have hBridge3 : q11EdgeS001G020082P04LogY = N3.frac (-173622934887) (925888692889) := rfl
  have hInt4 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173622934887 : Int) * (-173622934887 : Int) * (857269871619700959166321 : Int) = (30144923518775441702769 : Int) * 925888692889 * 925888692889 := rfl
  have hBridge8 : (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) = N3.frac (30144923518775441702769) (857269871619700959166321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P04LogY ^ 2) = (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) := pow_two q11EdgeS001G020082P04LogY
  have hBridge10 : (q11EdgeS001G020082P04LogY ^ 2) = N3.frac (30144923518775441702769) (857269871619700959166321) := hBridge9.trans hBridge8
  have hInt11 : (630017601091015055421923116865063337033078616359721463482643076732494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (540095108005446447508376514526293391523555326454810141154887789574150998942457128198825560351681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27393186798863666412734527226698285089159358268564269247596292022609 : Int) * (30144923518775441702769 : Int) * (540095108005446447508376514526293391523555326454810141154887789574150998942457128198825560351681 : Int) = (825765520987274292736527878284085707412697775387180735894916424912210082964764494005904321 : Int) * 630017601091015055421923116865063337033078616359721463482643076732494161 * 857269871619700959166321 := rfl
  have hBridge15 : (q11EdgeS001G020082P04LogP3 * (q11EdgeS001G020082P04LogY ^ 2)) = N3.frac (825765520987274292736527878284085707412697775387180735894916424912210082964764494005904321) (540095108005446447508376514526293391523555326454810141154887789574150998942457128198825560351681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (540095108005446447508376514526293391523555326454810141154887789574150998942457128198825560351681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (540095108005446447508376514526293391523555326454810141154887789574150998942457128198825560351681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (825765520987274292736527878284085707412697775387180735894916424912210082964764494005904321 : Int) * 540095108005446447508376514526293391523555326454810141154887789574150998942457128198825560351681 = (825765520987274292736527878284085707412697775387180735894916424912210082964764494005904321 : Int) * 540095108005446447508376514526293391523555326454810141154887789574150998942457128198825560351681 := rfl
  have hBridge19 : (q11EdgeS001G020082P04LogP3 * (q11EdgeS001G020082P04LogY ^ 2)) = q11EdgeS001G020082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P04LogY ^ 2) 3 q11EdgeS001G020082P04LogP3 q11EdgeS001G020082P04LogP4 q11EdgeS001G020082P04LogP3_exact hBridge19
theorem q11EdgeS001G020082P04LogP5_exact : (q11EdgeS001G020082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G020082P04LogP5 := by
  have hBridge1 : q11EdgeS001G020082P04LogP5 = N3.frac (24892638474603140427512478199288250073134150299965744409553426642077271286906130478763202936031732418615934764849) (463007263902257599824927105230043107040612903886315327102535606475607380021435026419248686930494839945956958985330935601) := rfl
  have hBridge2 : q11EdgeS001G020082P04LogP4 = N3.frac (825765520987274292736527878284085707412697775387180735894916424912210082964764494005904321) (540095108005446447508376514526293391523555326454810141154887789574150998942457128198825560351681) := rfl
  have hBridge3 : q11EdgeS001G020082P04LogY = N3.frac (-173622934887) (925888692889) := rfl
  have hInt4 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173622934887 : Int) * (-173622934887 : Int) * (857269871619700959166321 : Int) = (30144923518775441702769 : Int) * 925888692889 * 925888692889 := rfl
  have hBridge8 : (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) = N3.frac (30144923518775441702769) (857269871619700959166321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P04LogY ^ 2) = (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) := pow_two q11EdgeS001G020082P04LogY
  have hBridge10 : (q11EdgeS001G020082P04LogY ^ 2) = N3.frac (30144923518775441702769) (857269871619700959166321) := hBridge9.trans hBridge8
  have hInt11 : (540095108005446447508376514526293391523555326454810141154887789574150998942457128198825560351681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (463007263902257599824927105230043107040612903886315327102535606475607380021435026419248686930494839945956958985330935601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (825765520987274292736527878284085707412697775387180735894916424912210082964764494005904321 : Int) * (30144923518775441702769 : Int) * (463007263902257599824927105230043107040612903886315327102535606475607380021435026419248686930494839945956958985330935601 : Int) = (24892638474603140427512478199288250073134150299965744409553426642077271286906130478763202936031732418615934764849 : Int) * 540095108005446447508376514526293391523555326454810141154887789574150998942457128198825560351681 * 857269871619700959166321 := rfl
  have hBridge15 : (q11EdgeS001G020082P04LogP4 * (q11EdgeS001G020082P04LogY ^ 2)) = N3.frac (24892638474603140427512478199288250073134150299965744409553426642077271286906130478763202936031732418615934764849) (463007263902257599824927105230043107040612903886315327102535606475607380021435026419248686930494839945956958985330935601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (463007263902257599824927105230043107040612903886315327102535606475607380021435026419248686930494839945956958985330935601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (463007263902257599824927105230043107040612903886315327102535606475607380021435026419248686930494839945956958985330935601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24892638474603140427512478199288250073134150299965744409553426642077271286906130478763202936031732418615934764849 : Int) * 463007263902257599824927105230043107040612903886315327102535606475607380021435026419248686930494839945956958985330935601 = (24892638474603140427512478199288250073134150299965744409553426642077271286906130478763202936031732418615934764849 : Int) * 463007263902257599824927105230043107040612903886315327102535606475607380021435026419248686930494839945956958985330935601 := rfl
  have hBridge19 : (q11EdgeS001G020082P04LogP4 * (q11EdgeS001G020082P04LogY ^ 2)) = q11EdgeS001G020082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P04LogY ^ 2) 4 q11EdgeS001G020082P04LogP4 q11EdgeS001G020082P04LogP5 q11EdgeS001G020082P04LogP4_exact hBridge19
theorem q11EdgeS001G020082P04LogP6_exact : (q11EdgeS001G020082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G020082P04LogP6 := by
  have hBridge1 : q11EdgeS001G020082P04LogP6 = N3.frac (750386682997438643555136860282811759200537938906949557535093523627557655256133867277637117491706647458075259672958938987073132167166881) (396922177684477374751887830100995425173778745988930407222739717105366561501224910444701135242568539786030448718934809985563332570706167899093921) := rfl
  have hBridge2 : q11EdgeS001G020082P04LogP5 = N3.frac (24892638474603140427512478199288250073134150299965744409553426642077271286906130478763202936031732418615934764849) (463007263902257599824927105230043107040612903886315327102535606475607380021435026419248686930494839945956958985330935601) := rfl
  have hBridge3 : q11EdgeS001G020082P04LogY = N3.frac (-173622934887) (925888692889) := rfl
  have hInt4 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173622934887 : Int) * (-173622934887 : Int) * (857269871619700959166321 : Int) = (30144923518775441702769 : Int) * 925888692889 * 925888692889 := rfl
  have hBridge8 : (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) = N3.frac (30144923518775441702769) (857269871619700959166321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P04LogY ^ 2) = (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) := pow_two q11EdgeS001G020082P04LogY
  have hBridge10 : (q11EdgeS001G020082P04LogY ^ 2) = N3.frac (30144923518775441702769) (857269871619700959166321) := hBridge9.trans hBridge8
  have hInt11 : (463007263902257599824927105230043107040612903886315327102535606475607380021435026419248686930494839945956958985330935601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (396922177684477374751887830100995425173778745988930407222739717105366561501224910444701135242568539786030448718934809985563332570706167899093921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24892638474603140427512478199288250073134150299965744409553426642077271286906130478763202936031732418615934764849 : Int) * (30144923518775441702769 : Int) * (396922177684477374751887830100995425173778745988930407222739717105366561501224910444701135242568539786030448718934809985563332570706167899093921 : Int) = (750386682997438643555136860282811759200537938906949557535093523627557655256133867277637117491706647458075259672958938987073132167166881 : Int) * 463007263902257599824927105230043107040612903886315327102535606475607380021435026419248686930494839945956958985330935601 * 857269871619700959166321 := rfl
  have hBridge15 : (q11EdgeS001G020082P04LogP5 * (q11EdgeS001G020082P04LogY ^ 2)) = N3.frac (750386682997438643555136860282811759200537938906949557535093523627557655256133867277637117491706647458075259672958938987073132167166881) (396922177684477374751887830100995425173778745988930407222739717105366561501224910444701135242568539786030448718934809985563332570706167899093921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (396922177684477374751887830100995425173778745988930407222739717105366561501224910444701135242568539786030448718934809985563332570706167899093921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (396922177684477374751887830100995425173778745988930407222739717105366561501224910444701135242568539786030448718934809985563332570706167899093921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (750386682997438643555136860282811759200537938906949557535093523627557655256133867277637117491706647458075259672958938987073132167166881 : Int) * 396922177684477374751887830100995425173778745988930407222739717105366561501224910444701135242568539786030448718934809985563332570706167899093921 = (750386682997438643555136860282811759200537938906949557535093523627557655256133867277637117491706647458075259672958938987073132167166881 : Int) * 396922177684477374751887830100995425173778745988930407222739717105366561501224910444701135242568539786030448718934809985563332570706167899093921 := rfl
  have hBridge19 : (q11EdgeS001G020082P04LogP5 * (q11EdgeS001G020082P04LogY ^ 2)) = q11EdgeS001G020082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P04LogY ^ 2) 5 q11EdgeS001G020082P04LogP5 q11EdgeS001G020082P04LogP6 q11EdgeS001G020082P04LogP5_exact hBridge19
def q11EdgeS001G020082P04LogPositive : QI := ⟨((8648025211 : Rat) / 8589934592), ((553473614313 : Rat) / 549755813888)⟩
theorem q11EdgeS001G020082P04LogPositive_exact : logPos q11EdgeS001G020082P04LogArgument q11EdgeS001G020082P04LogK = q11EdgeS001G020082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G020082P04LogArgument q11EdgeS001G020082P04LogK q11EdgeS001G020082P04LogDown q11EdgeS001G020082P04LogUp q11EdgeS001G020082P04LogY q11EdgeS001G020082P04LogH0 q11EdgeS001G020082P04LogP6 q11EdgeS001G020082P04LogPositive
    q11EdgeS001G020082P04LogDown_exact q11EdgeS001G020082P04LogUp_exact q11EdgeS001G020082P04LogY_exact q11EdgeS001G020082P04LogH0_exact q11EdgeS001G020082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P04LogDown = N3.frac (376132879001) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G020082P04LogUp = N3.frac (752265758003) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G020082P04LogY = N3.frac (-173622934887) (925888692889) := rfl
  have hBridge7 : q11EdgeS001G020082P04LogH0 = N3.frac (180392429191957161112582218533448036788765018344007411528494560633132546191926426521540262840408785686303449545929894336332) (178257796602369175932596935513566596210635967996231400934476208493108841308252485171410744468240513379193429209352410206385) := rfl
  have hBridge8 : q11EdgeS001G020082P04LogP6 = N3.frac (750386682997438643555136860282811759200537938906949557535093523627557655256133867277637117491706647458075259672958938987073132167166881) (396922177684477374751887830100995425173778745988930407222739717105366561501224910444701135242568539786030448718934809985563332570706167899093921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (376132879001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376132879000 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G020082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (925888692889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 925888692888 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-173622934887 : Int) * 1 < (0 : Int) * 925888692889 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173622934886 rfl
  have hBridge16 : q11EdgeS001G020082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G020082P04LogY) = N3.frac (173622934887) (925888692889) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-173622934887) (925888692889))
  have hInt18 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (178257796602369175932596935513566596210635967996231400934476208493108841308252485171410744468240513379193429209352410206385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (165046878293440821584856254189943199691918596927439928289199469817553185442907222224143349307829596306335720579744855820151550371896265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-173622934887 : Int) * (180392429191957161112582218533448036788765018344007411528494560633132546191926426521540262840408785686303449545929894336332 : Int) * (165046878293440821584856254189943199691918596927439928289199469817553185442907222224143349307829596306335720579744855820151550371896265 : Int) = (-31320262987702936207943231004866853122973729353084959378457224245940045562321361757043974958089160269675801428236475760223760914414484 : Int) * 925888692889 * 178257796602369175932596935513566596210635967996231400934476208493108841308252485171410744468240513379193429209352410206385 := rfl
  have hBridge22 : (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogH0) = N3.frac (-31320262987702936207943231004866853122973729353084959378457224245940045562321361757043974958089160269675801428236475760223760914414484) (165046878293440821584856254189943199691918596927439928289199469817553185442907222224143349307829596306335720579744855820151550371896265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (165046878293440821584856254189943199691918596927439928289199469817553185442907222224143349307829596306335720579744855820151550371896265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165046878293440821584856254189943199691918596927439928289199469817553185442907222224143349307829596306335720579744855820151550371896265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-31320262987702936207943231004866853122973729353084959378457224245940045562321361757043974958089160269675801428236475760223760914414484 : Int) * (165046878293440821584856254189943199691918596927439928289199469817553185442907222224143349307829596306335720579744855820151550371896265 : Int) = (-62640525975405872415886462009733706245947458706169918756914448491880091124642723514087949916178320539351602856472951520447521828828968 : Int) * 1 * 165046878293440821584856254189943199691918596927439928289199469817553185442907222224143349307829596306335720579744855820151550371896265 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogH0)) = N3.frac (-62640525975405872415886462009733706245947458706169918756914448491880091124642723514087949916178320539351602856472951520447521828828968) (165046878293440821584856254189943199691918596927439928289199469817553185442907222224143349307829596306335720579744855820151550371896265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (396922177684477374751887830100995425173778745988930407222739717105366561501224910444701135242568539786030448718934809985563332570706167899093921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367505756274936161174119633697357163071918808800580326406648961348153480315577561904050417825996197253481123906328695761934818954217933967782241762135827769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173622934887 : Int) * (750386682997438643555136860282811759200537938906949557535093523627557655256133867277637117491706647458075259672958938987073132167166881 : Int) * (367505756274936161174119633697357163071918808800580326406648961348153480315577561904050417825996197253481123906328695761934818954217933967782241762135827769 : Int) = (130284338202136199597751129287256242472952921742214486979709003070242838817374123745700689201476952014118464872543766778377204160967160579125877447 : Int) * 925888692889 * 396922177684477374751887830100995425173778745988930407222739717105366561501224910444701135242568539786030448718934809985563332570706167899093921 := rfl
  have hBridge32 : ((-q11EdgeS001G020082P04LogY) * q11EdgeS001G020082P04LogP6) = N3.frac (130284338202136199597751129287256242472952921742214486979709003070242838817374123745700689201476952014118464872543766778377204160967160579125877447) (367505756274936161174119633697357163071918808800580326406648961348153480315577561904050417825996197253481123906328695761934818954217933967782241762135827769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (925888692889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-173622934887 : Int) * (-173622934887 : Int) * (857269871619700959166321 : Int) = (30144923518775441702769 : Int) * 925888692889 * 925888692889 := rfl
  have hBridge37 : (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) = N3.frac (30144923518775441702769) (857269871619700959166321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G020082P04LogY ^ 2) = (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogY) := pow_two q11EdgeS001G020082P04LogY
  have hBridge39 : (q11EdgeS001G020082P04LogY ^ 2) = N3.frac (30144923518775441702769) (857269871619700959166321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 857269871619700959166321 - (30144923518775441702769 : Int) * 1) * (857269871619700959166321 : Int) = (827124948100925517463552 : Int) * 1 * 857269871619700959166321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G020082P04LogY ^ 2)) = N3.frac (827124948100925517463552) (857269871619700959166321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (367505756274936161174119633697357163071918808800580326406648961348153480315577561904050417825996197253481123906328695761934818954217933967782241762135827769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (857269871619700959166321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (354582832838135090628469896073685734338281832404258144622682015912753931538899835583526524013559680325167057061104523962553697925701871413759179983083798528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (827124948100925517463552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (130284338202136199597751129287256242472952921742214486979709003070242838817374123745700689201476952014118464872543766778377204160967160579125877447 : Int) * 857269871619700959166321 * (354582832838135090628469896073685734338281832404258144622682015912753931538899835583526524013559680325167057061104523962553697925701871413759179983083798528 : Int) = (130284338202136199597751129287256242472952921742214486979709003070242838817374123745700689201476952014118464872543766778377204160967160579125877447 : Int) * 367505756274936161174119633697357163071918808800580326406648961348153480315577561904050417825996197253481123906328695761934818954217933967782241762135827769 * (827124948100925517463552 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G020082P04LogY) * q11EdgeS001G020082P04LogP6) / ((1 : Rat) - (q11EdgeS001G020082P04LogY ^ 2))) = N3.frac (130284338202136199597751129287256242472952921742214486979709003070242838817374123745700689201476952014118464872543766778377204160967160579125877447) (354582832838135090628469896073685734338281832404258144622682015912753931538899835583526524013559680325167057061104523962553697925701871413759179983083798528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (354582832838135090628469896073685734338281832404258144622682015912753931538899835583526524013559680325167057061104523962553697925701871413759179983083798528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (177291416419067545314234948036842867169140916202129072311341007956376965769449917791763262006779840162583528530552261981276848962850935706879589991541899264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (130284338202136199597751129287256242472952921742214486979709003070242838817374123745700689201476952014118464872543766778377204160967160579125877447 : Int) * (177291416419067545314234948036842867169140916202129072311341007956376965769449917791763262006779840162583528530552261981276848962850935706879589991541899264 : Int) = (130284338202136199597751129287256242472952921742214486979709003070242838817374123745700689201476952014118464872543766778377204160967160579125877447 : Int) * 1 * 354582832838135090628469896073685734338281832404258144622682015912753931538899835583526524013559680325167057061104523962553697925701871413759179983083798528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G020082P04LogY) * q11EdgeS001G020082P04LogP6) / ((1 : Rat) - (q11EdgeS001G020082P04LogY ^ 2)))) = N3.frac (130284338202136199597751129287256242472952921742214486979709003070242838817374123745700689201476952014118464872543766778377204160967160579125877447) (177291416419067545314234948036842867169140916202129072311341007956376965769449917791763262006779840162583528530552261981276848962850935706879589991541899264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G020082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G020082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G020082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G020082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((752265758003 : Int) * 549755813888 - (376132879001 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G020082P04LogUp - q11EdgeS001G020082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (752265758002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (376132879001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (752265758002 : Int) = (1 : Int) * 1099511627776 * (376132879001 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G020082P04LogUp - q11EdgeS001G020082P04LogDown) / q11EdgeS001G020082P04LogDown) = N3.frac (1) (752265758002) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (165046878293440821584856254189943199691918596927439928289199469817553185442907222224143349307829596306335720579744855820151550371896265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (177291416419067545314234948036842867169140916202129072311341007956376965769449917791763262006779840162583528530552261981276848962850935706879589991541899264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6205199574667364085998223181289500350919932067074517530896935278473193801930747122711714170237294405690423498569329169344689713699782749740785649703966474240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-62640525975405872415886462009733706245947458706169918756914448491880091124642723514087949916178320539351602856472951520447521828828968 : Int) * 177291416419067545314234948036842867169140916202129072311341007956376965769449917791763262006779840162583528530552261981276848962850935706879589991541899264 - (130284338202136199597751129287256242472952921742214486979709003070242838817374123745700689201476952014118464872543766778377204160967160579125877447 : Int) * 165046878293440821584856254189943199691918596927439928289199469817553185442907222224143349307829596306335720579744855820151550371896265) * (6205199574667364085998223181289500350919932067074517530896935278473193801930747122711714170237294405690423498569329169344689713699782749740785649703966474240 : Int) = (-2355070086215509064308477545878820908430732194090052113407274061010136244373201591846187565363313423597212751882642347606413703854105640772191653850032154933 : Int) * 165046878293440821584856254189943199691918596927439928289199469817553185442907222224143349307829596306335720579744855820151550371896265 * 177291416419067545314234948036842867169140916202129072311341007956376965769449917791763262006779840162583528530552261981276848962850935706879589991541899264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082P04LogY) * q11EdgeS001G020082P04LogP6) / ((1 : Rat) - (q11EdgeS001G020082P04LogY ^ 2))))) = N3.frac (-2355070086215509064308477545878820908430732194090052113407274061010136244373201591846187565363313423597212751882642347606413703854105640772191653850032154933) (6205199574667364085998223181289500350919932067074517530896935278473193801930747122711714170237294405690423498569329169344689713699782749740785649703966474240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G020082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6205199574667364085998223181289500350919932067074517530896935278473193801930747122711714170237294405690423498569329169344689713699782749740785649703966474240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (591773946253525169944593732956838641254418570239497902955716636512107258027147972365542809509019318169634199006016652044743510599115633939817967386624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2355070086215509064308477545878820908430732194090052113407274061010136244373201591846187565363313423597212751882642347606413703854105640772191653850032154933 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6205199574667364085998223181289500350919932067074517530896935278473193801930747122711714170237294405690423498569329169344689713699782749740785649703966474240) * (591773946253525169944593732956838641254418570239497902955716636512107258027147972365542809509019318169634199006016652044743510599115633939817967386624000000000000000000000 : Int) = (595775899292888778289806573518391409720071140306174862210998086022418241359113824890129786876136225791830416375158440750117864542731253065654272613723643519527344717123291 : Int) * 6205199574667364085998223181289500350919932067074517530896935278473193801930747122711714170237294405690423498569329169344689713699782749740785649703966474240 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082P04LogY) * q11EdgeS001G020082P04LogP6) / ((1 : Rat) - (q11EdgeS001G020082P04LogY ^ 2))))) + ((q11EdgeS001G020082P04LogK : Rat) * L2.lo)) = N3.frac (595775899292888778289806573518391409720071140306174862210998086022418241359113824890129786876136225791830416375158440750117864542731253065654272613723643519527344717123291) (591773946253525169944593732956838641254418570239497902955716636512107258027147972365542809509019318169634199006016652044743510599115633939817967386624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (165046878293440821584856254189943199691918596927439928289199469817553185442907222224143349307829596306335720579744855820151550371896265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (177291416419067545314234948036842867169140916202129072311341007956376965769449917791763262006779840162583528530552261981276848962850935706879589991541899264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6205199574667364085998223181289500350919932067074517530896935278473193801930747122711714170237294405690423498569329169344689713699782749740785649703966474240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-62640525975405872415886462009733706245947458706169918756914448491880091124642723514087949916178320539351602856472951520447521828828968 : Int) * 177291416419067545314234948036842867169140916202129072311341007956376965769449917791763262006779840162583528530552261981276848962850935706879589991541899264 + (130284338202136199597751129287256242472952921742214486979709003070242838817374123745700689201476952014118464872543766778377204160967160579125877447 : Int) * 165046878293440821584856254189943199691918596927439928289199469817553185442907222224143349307829596306335720579744855820151550371896265) * (6205199574667364085998223181289500350919932067074517530896935278473193801930747122711714170237294405690423498569329169344689713699782749740785649703966474240 : Int) = (-2355070077095605390158943574036241858322795220983347591452259972430506029456202874629998903164265179493826110894349806528350029367701349504490413311220733643 : Int) * 165046878293440821584856254189943199691918596927439928289199469817553185442907222224143349307829596306335720579744855820151550371896265 * 177291416419067545314234948036842867169140916202129072311341007956376965769449917791763262006779840162583528530552261981276848962850935706879589991541899264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P04LogY) * q11EdgeS001G020082P04LogP6) / ((1 : Rat) - (q11EdgeS001G020082P04LogY ^ 2))))) = N3.frac (-2355070077095605390158943574036241858322795220983347591452259972430506029456202874629998903164265179493826110894349806528350029367701349504490413311220733643) (6205199574667364085998223181289500350919932067074517530896935278473193801930747122711714170237294405690423498569329169344689713699782749740785649703966474240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6205199574667364085998223181289500350919932067074517530896935278473193801930747122711714170237294405690423498569329169344689713699782749740785649703966474240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (752265758002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6205199574667364085998223181289500350919932067074517530896935278473193801930747122711714170237294405690423498569329169344689713699782749740785649703966474240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2355070077095605390158943574036241858322795220983347591452259972430506029456202874629998903164265179493826110894349806528350029367701349504490413311220733643 : Int) * 752265758002 + (1 : Int) * 6205199574667364085998223181289500350919932067074517530896935278473193801930747122711714170237294405690423498569329169344689713699782749740785649703966474240) * (6205199574667364085998223181289500350919932067074517530896935278473193801930747122711714170237294405690423498569329169344689713699782749740785649703966474240 : Int) = (-2355070077087356710076590461366937672133915290629609262442251994807155374004427688963463225554200887806343552606331254470324158056902383202107971470585976523 : Int) * 6205199574667364085998223181289500350919932067074517530896935278473193801930747122711714170237294405690423498569329169344689713699782749740785649703966474240 * 752265758002 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P04LogY) * q11EdgeS001G020082P04LogP6) / ((1 : Rat) - (q11EdgeS001G020082P04LogY ^ 2))))) + ((q11EdgeS001G020082P04LogUp - q11EdgeS001G020082P04LogDown) / q11EdgeS001G020082P04LogDown)) = N3.frac (-2355070077087356710076590461366937672133915290629609262442251994807155374004427688963463225554200887806343552606331254470324158056902383202107971470585976523) (6205199574667364085998223181289500350919932067074517530896935278473193801930747122711714170237294405690423498569329169344689713699782749740785649703966474240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G020082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6205199574667364085998223181289500350919932067074517530896935278473193801930747122711714170237294405690423498569329169344689713699782749740785649703966474240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (591773946253525169944593732956838641254418570239497902955716636512107258027147972365542809509019318169634199006016652044743510599115633939817967386624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2355070077087356710076590461366937672133915290629609262442251994807155374004427688963463225554200887806343552606331254470324158056902383202107971470585976523 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6205199574667364085998223181289500350919932067074517530896935278473193801930747122711714170237294405690423498569329169344689713699782749740785649703966474240) * (591773946253525169944593732956838641254418570239497902955716636512107258027147972365542809509019318169634199006016652044743510599115633939817967386624000000000000000000000 : Int) = (595775900163417223938409772872679316792978907585134313091703149874454708475523867980918697495201894855044969027210908282034520349686773305367279759304483049469053405802789 : Int) * 6205199574667364085998223181289500350919932067074517530896935278473193801930747122711714170237294405690423498569329169344689713699782749740785649703966474240 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P04LogY) * q11EdgeS001G020082P04LogP6) / ((1 : Rat) - (q11EdgeS001G020082P04LogY ^ 2))))) + ((q11EdgeS001G020082P04LogUp - q11EdgeS001G020082P04LogDown) / q11EdgeS001G020082P04LogDown)) + ((q11EdgeS001G020082P04LogK : Rat) * L2.hi)) = N3.frac (595775900163417223938409772872679316792978907585134313091703149874454708475523867980918697495201894855044969027210908282034520349686773305367279759304483049469053405802789) (591773946253525169944593732956838641254418570239497902955716636512107258027147972365542809509019318169634199006016652044743510599115633939817967386624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (591773946253525169944593732956838641254418570239497902955716636512107258027147972365542809509019318169634199006016652044743510599115633939817967386624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1106947227008 : Int) * 591773946253525169944593732956838641254418570239497902955716636512107258027147972365542809509019318169634199006016652044743510599115633939817967386624000000000000000000000 ≤ (595775899292888778289806573518391409720071140306174862210998086022418241359113824890129786876136225791830416375158440750117864542731253065654272613723643519527344717123291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 313470583849217419683759887729621022610527662645398123639739492812691384884599209361995496517088891764939790267301506941406240304210525046123932032072432067303947492130816 rfl
  have hInt115 : (595775899292888778289806573518391409720071140306174862210998086022418241359113824890129786876136225791830416375158440750117864542731253065654272613723643519527344717123291 : Int) * 1099511627776 < ((1106947227008 : Int)+1) * 591773946253525169944593732956838641254418570239497902955716636512107258027147972365542809509019318169634199006016652044743510599115633939817967386624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278303362404307750260833845227217618643890907594099779315977143699415873142548763003547312991930426404694408738715145103337270294905108893694035354551567932696052507869183 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082P04LogY) * q11EdgeS001G020082P04LogP6) / ((1 : Rat) - (q11EdgeS001G020082P04LogY ^ 2))))) + ((q11EdgeS001G020082P04LogK : Rat) * L2.lo))) = N3.frac (1106947227008) 1099511627776 := root129_rdn_cert (1106947227008 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (591773946253525169944593732956838641254418570239497902955716636512107258027147972365542809509019318169634199006016652044743510599115633939817967386624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1106947228626 : Int)-1) * 591773946253525169944593732956838641254418570239497902955716636512107258027147972365542809509019318169634199006016652044743510599115633939817967386624000000000000000000000 < (595775900163417223938409772872679316792978907585134313091703149874454708475523867980918697495201894855044969027210908282034520349686773305367279759304483049469053405802789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 571147792305865442030222527606580824618195698720430590764571024411558515213945161057938172366409241056306320913446610063136483129992650077978944423919242752101217430667263 rfl
  have hInt119 : (595775900163417223938409772872679316792978907585134313091703149874454708475523867980918697495201894855044969027210908282034520349686773305367279759304483049469053405802789 : Int) * 1099511627776 ≤ (1106947228626 : Int) * 591773946253525169944593732956838641254418570239497902955716636512107258027147972365542809509019318169634199006016652044743510599115633939817967386624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20626153947659727914371205350257816636222871519067312191145612100548742813202811307604637142610077113327878092570041981607027469122983861839022962704757247898782569332736 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P04LogY) * q11EdgeS001G020082P04LogP6) / ((1 : Rat) - (q11EdgeS001G020082P04LogY ^ 2))))) + ((q11EdgeS001G020082P04LogUp - q11EdgeS001G020082P04LogDown) / q11EdgeS001G020082P04LogDown)) + ((q11EdgeS001G020082P04LogK : Rat) * L2.hi))) = N3.frac (1106947228626) 1099511627776 := root129_rup_cert (1106947228626 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G020082P04LogPositive.lo = N3.frac (8648025211) (8589934592) := rfl
  have hBridge122 : q11EdgeS001G020082P04LogPositive.hi = N3.frac (553473614313) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1106947227008 : Int) * 8589934592 = (8648025211 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082P04LogY) * q11EdgeS001G020082P04LogP6) / ((1 : Rat) - (q11EdgeS001G020082P04LogY ^ 2))))) + ((q11EdgeS001G020082P04LogK : Rat) * L2.lo))) = q11EdgeS001G020082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1106947228626 : Int) * 549755813888 = (553473614313 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G020082P04LogY * q11EdgeS001G020082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P04LogY) * q11EdgeS001G020082P04LogP6) / ((1 : Rat) - (q11EdgeS001G020082P04LogY ^ 2))))) + ((q11EdgeS001G020082P04LogUp - q11EdgeS001G020082P04LogDown) / q11EdgeS001G020082P04LogDown)) + ((q11EdgeS001G020082P04LogK : Rat) * L2.hi))) = q11EdgeS001G020082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G020082P04LogValue : QI := ⟨((8648025211 : Rat) / 8589934592), ((553473614313 : Rat) / 549755813888)⟩
theorem q11EdgeS001G020082P04LogValue_exact : logI q11EdgeS001G020082P04LogArgument = q11EdgeS001G020082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G020082P04LogArgument q11EdgeS001G020082P04LogK q11EdgeS001G020082P04LogPositive q11EdgeS001G020082P04LogValue q11EdgeS001G020082P04LogK_exact q11EdgeS001G020082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P04LogArgument = N3.frac (68713553960698589859833889265202918869219081) (25107932523135541619802086076706002025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25107932523135541619802086076706002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25107932523135541619802086076706002024999999 rfl
  have hInt7 : (0 : Int) * 25107932523135541619802086076706002025000000 < (68713553960698589859833889265202918869219081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68713553960698589859833889265202918869219080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G020082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082P04LogPositive.lo = N3.frac (8648025211) (8589934592) := rfl
  have hBridge10 : q11EdgeS001G020082P04LogPositive.hi = N3.frac (553473614313) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G020082P04LogValue.lo = N3.frac (8648025211) (8589934592) := rfl
  have hBridge12 : q11EdgeS001G020082P04LogValue.hi = N3.frac (553473614313) (549755813888) := rfl
  have hInt13 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8648025211 : Int) * 8589934592 = (8648025211 : Int) * 8589934592 := rfl
  have hBridge16 : q11EdgeS001G020082P04LogPositive.lo = q11EdgeS001G020082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (553473614313 : Int) * 549755813888 = (553473614313 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G020082P04LogPositive.hi = q11EdgeS001G020082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G020082P04AtanMagnitude : Rat := ((8272294378507347279491 : Rat) / 531695096850000000000)
def q11EdgeS001G020082P04AtanReduced : Rat := ((531695096850000000000 : Rat) / 8272294378507347279491)
def q11EdgeS001G020082P04AtanRatio : Rat := ((531695096850000000000 : Rat) / 8272294378507347279491)
def q11EdgeS001G020082P04AtanDown : Rat := ((35335114701 : Rat) / 549755813888)
def q11EdgeS001G020082P04AtanUp : Rat := ((70670229403 : Rat) / 1099511627776)
def q11EdgeS001G020082P04AtanIndex : Nat := 0
theorem q11EdgeS001G020082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G020082P04AtanArgument = q11EdgeS001G020082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G020082P04AtanArgument = N3.frac (8272294378507347279491) (531695096850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt5 : (0 : Int) * 531695096850000000000 ≤ (8272294378507347279491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8272294378507347279491 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G020082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G020082P04AtanMagnitude = N3.frac (8272294378507347279491) (531695096850000000000) := rfl
  have hInt8 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8272294378507347279491 : Int) * 531695096850000000000 = (8272294378507347279491 : Int) * 531695096850000000000 := rfl
  have hBridge11 : q11EdgeS001G020082P04AtanArgument = q11EdgeS001G020082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G020082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G020082P04AtanMagnitude = q11EdgeS001G020082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G020082P04AtanMagnitude = N3.frac (8272294378507347279491) (531695096850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt5 : (1 : Int) * 531695096850000000000 < (8272294378507347279491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7740599281657347279490 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G020082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8272294378507347279491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8272294378507347279491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 531695096850000000000 * (8272294378507347279491 : Int) = (531695096850000000000 : Int) * 1 * (8272294378507347279491 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G020082P04AtanMagnitude) = N3.frac (531695096850000000000) (8272294378507347279491) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G020082P04AtanReduced = N3.frac (531695096850000000000) (8272294378507347279491) := rfl
  have hInt14 : (8272294378507347279491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8272294378507347279491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (531695096850000000000 : Int) * 8272294378507347279491 = (531695096850000000000 : Int) * 8272294378507347279491 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G020082P04AtanMagnitude) = q11EdgeS001G020082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G020082P04AtanIndex_exact : atIdx q11EdgeS001G020082P04AtanReduced = q11EdgeS001G020082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G020082P04AtanReduced = N3.frac (531695096850000000000) (8272294378507347279491) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8272294378507347279491 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8272294378507347279490 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (531695096850000000000 : Int) * 8 < (1 : Int) * 8272294378507347279491 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4018733603707347279490 rfl
  have hBridge13 : q11EdgeS001G020082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G020082P04AtanIndex]
theorem q11EdgeS001G020082P04AtanRatio_exact : (q11EdgeS001G020082P04AtanReduced - (q11EdgeS001G020082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G020082P04AtanReduced * ((q11EdgeS001G020082P04AtanIndex : Rat) / 4)) = q11EdgeS001G020082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G020082P04AtanReduced = N3.frac (531695096850000000000) (8272294378507347279491) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G020082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G020082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G020082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G020082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8272294378507347279491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8272294378507347279491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((531695096850000000000 : Int) * 1 - (0 : Int) * 8272294378507347279491) * (8272294378507347279491 : Int) = (531695096850000000000 : Int) * 8272294378507347279491 * 1 := rfl
  have hBridge16 : (q11EdgeS001G020082P04AtanReduced - ((q11EdgeS001G020082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (531695096850000000000) (8272294378507347279491) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8272294378507347279491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (531695096850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8272294378507347279491 * 1 := rfl
  have hBridge22 : (q11EdgeS001G020082P04AtanReduced * ((q11EdgeS001G020082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G020082P04AtanReduced * ((q11EdgeS001G020082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8272294378507347279491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8272294378507347279491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (531695096850000000000 : Int) * 1 * (8272294378507347279491 : Int) = (531695096850000000000 : Int) * 8272294378507347279491 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082P04AtanReduced - ((q11EdgeS001G020082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082P04AtanReduced * ((q11EdgeS001G020082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (531695096850000000000) (8272294378507347279491) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G020082P04AtanRatio = N3.frac (531695096850000000000) (8272294378507347279491) := rfl
  have hInt35 : (8272294378507347279491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8272294378507347279491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (531695096850000000000 : Int) * 8272294378507347279491 = (531695096850000000000 : Int) * 8272294378507347279491 := rfl
  have hBridge38 : ((q11EdgeS001G020082P04AtanReduced - ((q11EdgeS001G020082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082P04AtanReduced * ((q11EdgeS001G020082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G020082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G020082P04AtanDown_exact : rdn q11EdgeS001G020082P04AtanRatio = q11EdgeS001G020082P04AtanDown := by
  have hBridge1 : q11EdgeS001G020082P04AtanRatio = N3.frac (531695096850000000000) (8272294378507347279491) := rfl
  have hInt2 : 0 < (8272294378507347279491 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (70670229402 : Int) * 8272294378507347279491 ≤ (531695096850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8072219521490420205618 rfl
  have hInt4 : (531695096850000000000 : Int) * 1099511627776 < ((70670229402 : Int)+1) * 8272294378507347279491 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200074857016927073872 rfl
  have hBridge5 : (rdn q11EdgeS001G020082P04AtanRatio) = N3.frac (70670229402) 1099511627776 := root129_rdn_cert (70670229402 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082P04AtanDown = N3.frac (35335114701) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70670229402 : Int) * 549755813888 = (35335114701 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G020082P04AtanRatio) = q11EdgeS001G020082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G020082P04AtanUp_exact : rup q11EdgeS001G020082P04AtanRatio = q11EdgeS001G020082P04AtanUp := by
  have hBridge1 : q11EdgeS001G020082P04AtanRatio = N3.frac (531695096850000000000) (8272294378507347279491) := rfl
  have hInt2 : 0 < (8272294378507347279491 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((70670229403 : Int)-1) * 8272294378507347279491 < (531695096850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8072219521490420205617 rfl
  have hInt4 : (531695096850000000000 : Int) * 1099511627776 ≤ (70670229403 : Int) * 8272294378507347279491 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200074857016927073873 rfl
  have hBridge5 : (rup q11EdgeS001G020082P04AtanRatio) = N3.frac (70670229403) 1099511627776 := root129_rup_cert (70670229403 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082P04AtanUp = N3.frac (70670229403) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70670229403 : Int) * 1099511627776 = (70670229403 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G020082P04AtanRatio) = q11EdgeS001G020082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G020082P04AtanH0 : Rat := ((969531799218485213995081188709728689460033467520350834290528015171749908549220821608460454024287822733123589414076688133 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G020082P04AtanH1 : Rat := ((3204385274023872139675643751975114408071587136245670220855958072582530088459340546023814213206921 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G020082P04AtanH2 : Rat := ((2119485254421004872969563170187438108966949968114127888944128534619477813 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G020082P04AtanH3 : Rat := ((1001564787434496155105784947676059778750815623671 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G020082P04AtanH4 : Rat := ((3313308870961834793567375 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G020082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082P04AtanP1 : Rat := ((1248570330932826319401 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G020082P04AtanP2 : Rat := ((1558927871285707431764548886827216468998801 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G020082P04AtanP3 : Rat := ((1946431088151602200744797623196426812611431765584372956312038201 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G020082P04AtanP4 : Rat := ((2430256107871387197740800675399439387988039205791155007972522766354216295907339437601 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G020082P04AtanP5 : Rat := ((3034345672856500371348472498096403394914858117023270942334455711687073960951286717776593925649714135197001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G020082P04AtanP6 : Rat := ((3788593980923030217100764923386736074184704678829112195220889513715358028437050394400393929623056992038580837903952150883316401 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G020082P04AtanH6_exact : hsum (-q11EdgeS001G020082P04AtanDown ^ 2) 6 0 = q11EdgeS001G020082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G020082P04AtanDown = N3.frac (35335114701) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35335114701 : Int) * (35335114701 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1248570330932826319401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P04AtanDown ^ 2) = (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) := pow_two q11EdgeS001G020082P04AtanDown
  have hBridge8 : (q11EdgeS001G020082P04AtanDown ^ 2) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P04AtanDown ^ 2)) = N3.frac (-1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G020082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G020082P04AtanH5_exact : hsum (-q11EdgeS001G020082P04AtanDown ^ 2) 5 1 = q11EdgeS001G020082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G020082P04AtanDown = N3.frac (35335114701) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35335114701 : Int) * (35335114701 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1248570330932826319401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P04AtanDown ^ 2) = (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) := pow_two q11EdgeS001G020082P04AtanDown
  have hBridge8 : (q11EdgeS001G020082P04AtanDown ^ 2) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P04AtanDown ^ 2)) = N3.frac (-1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1248570330932826319401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P04AtanDown ^ 2)) * q11EdgeS001G020082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082P04AtanDown ^ 2)) * q11EdgeS001G020082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082P04AtanDown ^ 2)) * q11EdgeS001G020082P04AtanH6)) = q11EdgeS001G020082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P04AtanDown ^ 2) 5 0 q11EdgeS001G020082P04AtanH6 q11EdgeS001G020082P04AtanH5 q11EdgeS001G020082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7e23c8fa1fd919a5 : q11EdgeS001G020082P04AtanH4 = N3.frac (3313308870961834793567375) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G020082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P04AtanH4_exact : hsum (-q11EdgeS001G020082P04AtanDown ^ 2) 4 2 = q11EdgeS001G020082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G020082P04AtanDown = N3.frac (35335114701) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35335114701 : Int) * (35335114701 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1248570330932826319401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P04AtanDown ^ 2) = (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) := pow_two q11EdgeS001G020082P04AtanDown
  have hBridge8 : (q11EdgeS001G020082P04AtanDown ^ 2) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P04AtanDown ^ 2)) = N3.frac (-1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P04AtanH4 = N3.frac (3313308870961834793567375) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7e23c8fa1fd919a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1248570330932826319401 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1248570330932826319401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P04AtanDown ^ 2)) * q11EdgeS001G020082P04AtanH5) = N3.frac (-1248570330932826319401) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1248570330932826319401 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3313308870961834793567375 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082P04AtanDown ^ 2)) * q11EdgeS001G020082P04AtanH5)) = N3.frac (3313308870961834793567375) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3313308870961834793567375 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3313308870961834793567375 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082P04AtanDown ^ 2)) * q11EdgeS001G020082P04AtanH5)) = q11EdgeS001G020082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P04AtanDown ^ 2) 4 1 q11EdgeS001G020082P04AtanH5 q11EdgeS001G020082P04AtanH4 q11EdgeS001G020082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4a6bbf98b1b9b6bc : q11EdgeS001G020082P04AtanH3 = N3.frac (1001564787434496155105784947676059778750815623671) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G020082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P04AtanH3_exact : hsum (-q11EdgeS001G020082P04AtanDown ^ 2) 3 3 = q11EdgeS001G020082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G020082P04AtanDown = N3.frac (35335114701) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35335114701 : Int) * (35335114701 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1248570330932826319401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P04AtanDown ^ 2) = (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) := pow_two q11EdgeS001G020082P04AtanDown
  have hBridge8 : (q11EdgeS001G020082P04AtanDown ^ 2) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P04AtanDown ^ 2)) = N3.frac (-1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P04AtanH3 = N3.frac (1001564787434496155105784947676059778750815623671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4a6bbf98b1b9b6bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P04AtanH4 = N3.frac (3313308870961834793567375) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7e23c8fa1fd919a5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1248570330932826319401 : Int) * (3313308870961834793567375 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-459655461499943022749767830912113894662571375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P04AtanDown ^ 2)) * q11EdgeS001G020082P04AtanH4) = N3.frac (-459655461499943022749767830912113894662571375) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-459655461499943022749767830912113894662571375 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1001564787434496155105784947676059778750815623671 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082P04AtanDown ^ 2)) * q11EdgeS001G020082P04AtanH4)) = N3.frac (1001564787434496155105784947676059778750815623671) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1001564787434496155105784947676059778750815623671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1001564787434496155105784947676059778750815623671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082P04AtanDown ^ 2)) * q11EdgeS001G020082P04AtanH4)) = q11EdgeS001G020082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P04AtanDown ^ 2) 3 2 q11EdgeS001G020082P04AtanH4 q11EdgeS001G020082P04AtanH3 q11EdgeS001G020082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_678a17a31e3d7b39 : q11EdgeS001G020082P04AtanH2 = N3.frac (2119485254421004872969563170187438108966949968114127888944128534619477813) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G020082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P04AtanH2_exact : hsum (-q11EdgeS001G020082P04AtanDown ^ 2) 2 4 = q11EdgeS001G020082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G020082P04AtanDown = N3.frac (35335114701) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35335114701 : Int) * (35335114701 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1248570330932826319401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P04AtanDown ^ 2) = (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) := pow_two q11EdgeS001G020082P04AtanDown
  have hBridge8 : (q11EdgeS001G020082P04AtanDown ^ 2) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P04AtanDown ^ 2)) = N3.frac (-1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P04AtanH2 = N3.frac (2119485254421004872969563170187438108966949968114127888944128534619477813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_678a17a31e3d7b39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P04AtanH3 = N3.frac (1001564787434496155105784947676059778750815623671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4a6bbf98b1b9b6bc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1248570330932826319401 : Int) * (1001564787434496155105784947676059778750815623671 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1250524078097754712068327078777146077598319062870234009185785262141071 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P04AtanDown ^ 2)) * q11EdgeS001G020082P04AtanH3) = N3.frac (-1250524078097754712068327078777146077598319062870234009185785262141071) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1250524078097754712068327078777146077598319062870234009185785262141071 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2119485254421004872969563170187438108966949968114127888944128534619477813 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082P04AtanDown ^ 2)) * q11EdgeS001G020082P04AtanH3)) = N3.frac (2119485254421004872969563170187438108966949968114127888944128534619477813) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2119485254421004872969563170187438108966949968114127888944128534619477813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2119485254421004872969563170187438108966949968114127888944128534619477813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082P04AtanDown ^ 2)) * q11EdgeS001G020082P04AtanH3)) = q11EdgeS001G020082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P04AtanDown ^ 2) 2 3 q11EdgeS001G020082P04AtanH3 q11EdgeS001G020082P04AtanH2 q11EdgeS001G020082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_414a5dc3a4e1c2f9 : q11EdgeS001G020082P04AtanH1 = N3.frac (3204385274023872139675643751975114408071587136245670220855958072582530088459340546023814213206921) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G020082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P04AtanH1_exact : hsum (-q11EdgeS001G020082P04AtanDown ^ 2) 1 5 = q11EdgeS001G020082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G020082P04AtanDown = N3.frac (35335114701) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35335114701 : Int) * (35335114701 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1248570330932826319401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P04AtanDown ^ 2) = (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) := pow_two q11EdgeS001G020082P04AtanDown
  have hBridge8 : (q11EdgeS001G020082P04AtanDown ^ 2) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P04AtanDown ^ 2)) = N3.frac (-1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P04AtanH1 = N3.frac (3204385274023872139675643751975114408071587136245670220855958072582530088459340546023814213206921) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_414a5dc3a4e1c2f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P04AtanH2 = N3.frac (2119485254421004872969563170187438108966949968114127888944128534619477813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_678a17a31e3d7b39
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1248570330932826319401 : Int) * (2119485254421004872969563170187438108966949968114127888944128534619477813 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-2646326405519679642081453606312858926712153943254869649069990143785015338483635386385370950013 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P04AtanDown ^ 2)) * q11EdgeS001G020082P04AtanH2) = N3.frac (-2646326405519679642081453606312858926712153943254869649069990143785015338483635386385370950013) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-2646326405519679642081453606312858926712153943254869649069990143785015338483635386385370950013 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3204385274023872139675643751975114408071587136245670220855958072582530088459340546023814213206921 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082P04AtanDown ^ 2)) * q11EdgeS001G020082P04AtanH2)) = N3.frac (3204385274023872139675643751975114408071587136245670220855958072582530088459340546023814213206921) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3204385274023872139675643751975114408071587136245670220855958072582530088459340546023814213206921 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3204385274023872139675643751975114408071587136245670220855958072582530088459340546023814213206921 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082P04AtanDown ^ 2)) * q11EdgeS001G020082P04AtanH2)) = q11EdgeS001G020082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P04AtanDown ^ 2) 1 4 q11EdgeS001G020082P04AtanH2 q11EdgeS001G020082P04AtanH1 q11EdgeS001G020082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_214734b02f4ec5e4 : q11EdgeS001G020082P04AtanH0 = N3.frac (969531799218485213995081188709728689460033467520350834290528015171749908549220821608460454024287822733123589414076688133) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G020082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P04AtanH0_exact : hsum (-q11EdgeS001G020082P04AtanDown ^ 2) 0 6 = q11EdgeS001G020082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G020082P04AtanDown = N3.frac (35335114701) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35335114701 : Int) * (35335114701 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1248570330932826319401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P04AtanDown ^ 2) = (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) := pow_two q11EdgeS001G020082P04AtanDown
  have hBridge8 : (q11EdgeS001G020082P04AtanDown ^ 2) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P04AtanDown ^ 2)) = N3.frac (-1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P04AtanH0 = N3.frac (969531799218485213995081188709728689460033467520350834290528015171749908549220821608460454024287822733123589414076688133) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_214734b02f4ec5e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P04AtanH1 = N3.frac (3204385274023872139675643751975114408071587136245670220855958072582530088459340546023814213206921) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_414a5dc3a4e1c2f9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1248570330932826319401 : Int) * (3204385274023872139675643751975114408071587136245670220855958072582530088459340546023814213206921 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1333633460674753795474359357809954697131308103917771607717934308864675900470447856787066496076498656351724267083258107 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P04AtanDown ^ 2)) * q11EdgeS001G020082P04AtanH1) = N3.frac (-1333633460674753795474359357809954697131308103917771607717934308864675900470447856787066496076498656351724267083258107) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1333633460674753795474359357809954697131308103917771607717934308864675900470447856787066496076498656351724267083258107 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969531799218485213995081188709728689460033467520350834290528015171749908549220821608460454024287822733123589414076688133 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082P04AtanDown ^ 2)) * q11EdgeS001G020082P04AtanH1)) = N3.frac (969531799218485213995081188709728689460033467520350834290528015171749908549220821608460454024287822733123589414076688133) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969531799218485213995081188709728689460033467520350834290528015171749908549220821608460454024287822733123589414076688133 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969531799218485213995081188709728689460033467520350834290528015171749908549220821608460454024287822733123589414076688133 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082P04AtanDown ^ 2)) * q11EdgeS001G020082P04AtanH1)) = q11EdgeS001G020082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P04AtanDown ^ 2) 0 5 q11EdgeS001G020082P04AtanH1 q11EdgeS001G020082P04AtanH0 q11EdgeS001G020082P04AtanH1_exact hBridge33
theorem q11EdgeS001G020082P04AtanP0_exact : (q11EdgeS001G020082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G020082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G020082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0af4686e764cf7c6 : q11EdgeS001G020082P04AtanP1 = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G020082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P04AtanP1_exact : (q11EdgeS001G020082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G020082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G020082P04AtanP1 = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0af4686e764cf7c6
  have hBridge2 : q11EdgeS001G020082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082P04AtanDown = N3.frac (35335114701) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35335114701 : Int) * (35335114701 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1248570330932826319401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P04AtanDown ^ 2) = (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) := pow_two q11EdgeS001G020082P04AtanDown
  have hBridge10 : (q11EdgeS001G020082P04AtanDown ^ 2) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1248570330932826319401 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1248570330932826319401 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P04AtanP0 * (q11EdgeS001G020082P04AtanDown ^ 2)) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1248570330932826319401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1248570330932826319401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P04AtanP0 * (q11EdgeS001G020082P04AtanDown ^ 2)) = q11EdgeS001G020082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P04AtanDown ^ 2) 0 q11EdgeS001G020082P04AtanP0 q11EdgeS001G020082P04AtanP1 q11EdgeS001G020082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_17b599be9026f5b1 : q11EdgeS001G020082P04AtanP2 = N3.frac (1558927871285707431764548886827216468998801) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G020082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P04AtanP2_exact : (q11EdgeS001G020082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G020082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G020082P04AtanP2 = N3.frac (1558927871285707431764548886827216468998801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_17b599be9026f5b1
  have hBridge2 : q11EdgeS001G020082P04AtanP1 = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0af4686e764cf7c6
  have hBridge3 : q11EdgeS001G020082P04AtanDown = N3.frac (35335114701) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35335114701 : Int) * (35335114701 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1248570330932826319401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P04AtanDown ^ 2) = (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) := pow_two q11EdgeS001G020082P04AtanDown
  have hBridge10 : (q11EdgeS001G020082P04AtanDown ^ 2) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1248570330932826319401 : Int) * (1248570330932826319401 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1558927871285707431764548886827216468998801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P04AtanP1 * (q11EdgeS001G020082P04AtanDown ^ 2)) = N3.frac (1558927871285707431764548886827216468998801) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1558927871285707431764548886827216468998801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1558927871285707431764548886827216468998801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P04AtanP1 * (q11EdgeS001G020082P04AtanDown ^ 2)) = q11EdgeS001G020082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P04AtanDown ^ 2) 1 q11EdgeS001G020082P04AtanP1 q11EdgeS001G020082P04AtanP2 q11EdgeS001G020082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bb0e8848285e5f59 : q11EdgeS001G020082P04AtanP3 = N3.frac (1946431088151602200744797623196426812611431765584372956312038201) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G020082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P04AtanP3_exact : (q11EdgeS001G020082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G020082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G020082P04AtanP3 = N3.frac (1946431088151602200744797623196426812611431765584372956312038201) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bb0e8848285e5f59
  have hBridge2 : q11EdgeS001G020082P04AtanP2 = N3.frac (1558927871285707431764548886827216468998801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_17b599be9026f5b1
  have hBridge3 : q11EdgeS001G020082P04AtanDown = N3.frac (35335114701) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35335114701 : Int) * (35335114701 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1248570330932826319401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P04AtanDown ^ 2) = (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) := pow_two q11EdgeS001G020082P04AtanDown
  have hBridge10 : (q11EdgeS001G020082P04AtanDown ^ 2) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1558927871285707431764548886827216468998801 : Int) * (1248570330932826319401 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1946431088151602200744797623196426812611431765584372956312038201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P04AtanP2 * (q11EdgeS001G020082P04AtanDown ^ 2)) = N3.frac (1946431088151602200744797623196426812611431765584372956312038201) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1946431088151602200744797623196426812611431765584372956312038201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1946431088151602200744797623196426812611431765584372956312038201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P04AtanP2 * (q11EdgeS001G020082P04AtanDown ^ 2)) = q11EdgeS001G020082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P04AtanDown ^ 2) 2 q11EdgeS001G020082P04AtanP2 q11EdgeS001G020082P04AtanP3 q11EdgeS001G020082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_080d3206fe782910 : q11EdgeS001G020082P04AtanP4 = N3.frac (2430256107871387197740800675399439387988039205791155007972522766354216295907339437601) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G020082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P04AtanP4_exact : (q11EdgeS001G020082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G020082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G020082P04AtanP4 = N3.frac (2430256107871387197740800675399439387988039205791155007972522766354216295907339437601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_080d3206fe782910
  have hBridge2 : q11EdgeS001G020082P04AtanP3 = N3.frac (1946431088151602200744797623196426812611431765584372956312038201) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bb0e8848285e5f59
  have hBridge3 : q11EdgeS001G020082P04AtanDown = N3.frac (35335114701) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35335114701 : Int) * (35335114701 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1248570330932826319401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P04AtanDown ^ 2) = (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) := pow_two q11EdgeS001G020082P04AtanDown
  have hBridge10 : (q11EdgeS001G020082P04AtanDown ^ 2) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1946431088151602200744797623196426812611431765584372956312038201 : Int) * (1248570330932826319401 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2430256107871387197740800675399439387988039205791155007972522766354216295907339437601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P04AtanP3 * (q11EdgeS001G020082P04AtanDown ^ 2)) = N3.frac (2430256107871387197740800675399439387988039205791155007972522766354216295907339437601) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2430256107871387197740800675399439387988039205791155007972522766354216295907339437601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2430256107871387197740800675399439387988039205791155007972522766354216295907339437601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P04AtanP3 * (q11EdgeS001G020082P04AtanDown ^ 2)) = q11EdgeS001G020082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P04AtanDown ^ 2) 3 q11EdgeS001G020082P04AtanP3 q11EdgeS001G020082P04AtanP4 q11EdgeS001G020082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_09238c48da1bc560 : q11EdgeS001G020082P04AtanP5 = N3.frac (3034345672856500371348472498096403394914858117023270942334455711687073960951286717776593925649714135197001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G020082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P04AtanP5_exact : (q11EdgeS001G020082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G020082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G020082P04AtanP5 = N3.frac (3034345672856500371348472498096403394914858117023270942334455711687073960951286717776593925649714135197001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_09238c48da1bc560
  have hBridge2 : q11EdgeS001G020082P04AtanP4 = N3.frac (2430256107871387197740800675399439387988039205791155007972522766354216295907339437601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_080d3206fe782910
  have hBridge3 : q11EdgeS001G020082P04AtanDown = N3.frac (35335114701) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35335114701 : Int) * (35335114701 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1248570330932826319401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P04AtanDown ^ 2) = (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) := pow_two q11EdgeS001G020082P04AtanDown
  have hBridge10 : (q11EdgeS001G020082P04AtanDown ^ 2) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2430256107871387197740800675399439387988039205791155007972522766354216295907339437601 : Int) * (1248570330932826319401 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3034345672856500371348472498096403394914858117023270942334455711687073960951286717776593925649714135197001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P04AtanP4 * (q11EdgeS001G020082P04AtanDown ^ 2)) = N3.frac (3034345672856500371348472498096403394914858117023270942334455711687073960951286717776593925649714135197001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3034345672856500371348472498096403394914858117023270942334455711687073960951286717776593925649714135197001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3034345672856500371348472498096403394914858117023270942334455711687073960951286717776593925649714135197001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P04AtanP4 * (q11EdgeS001G020082P04AtanDown ^ 2)) = q11EdgeS001G020082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P04AtanDown ^ 2) 4 q11EdgeS001G020082P04AtanP4 q11EdgeS001G020082P04AtanP5 q11EdgeS001G020082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_db8b5db13c45aae7 : q11EdgeS001G020082P04AtanP6 = N3.frac (3788593980923030217100764923386736074184704678829112195220889513715358028437050394400393929623056992038580837903952150883316401) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G020082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P04AtanP6_exact : (q11EdgeS001G020082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G020082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G020082P04AtanP6 = N3.frac (3788593980923030217100764923386736074184704678829112195220889513715358028437050394400393929623056992038580837903952150883316401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_db8b5db13c45aae7
  have hBridge2 : q11EdgeS001G020082P04AtanP5 = N3.frac (3034345672856500371348472498096403394914858117023270942334455711687073960951286717776593925649714135197001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_09238c48da1bc560
  have hBridge3 : q11EdgeS001G020082P04AtanDown = N3.frac (35335114701) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35335114701 : Int) * (35335114701 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1248570330932826319401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P04AtanDown ^ 2) = (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanDown) := pow_two q11EdgeS001G020082P04AtanDown
  have hBridge10 : (q11EdgeS001G020082P04AtanDown ^ 2) = N3.frac (1248570330932826319401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3034345672856500371348472498096403394914858117023270942334455711687073960951286717776593925649714135197001 : Int) * (1248570330932826319401 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3788593980923030217100764923386736074184704678829112195220889513715358028437050394400393929623056992038580837903952150883316401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P04AtanP5 * (q11EdgeS001G020082P04AtanDown ^ 2)) = N3.frac (3788593980923030217100764923386736074184704678829112195220889513715358028437050394400393929623056992038580837903952150883316401) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3788593980923030217100764923386736074184704678829112195220889513715358028437050394400393929623056992038580837903952150883316401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3788593980923030217100764923386736074184704678829112195220889513715358028437050394400393929623056992038580837903952150883316401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P04AtanP5 * (q11EdgeS001G020082P04AtanDown ^ 2)) = q11EdgeS001G020082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P04AtanDown ^ 2) 5 q11EdgeS001G020082P04AtanP5 q11EdgeS001G020082P04AtanP6 q11EdgeS001G020082P04AtanP5_exact hBridge19
def q11EdgeS001G020082P04AtanSeries : QI := ⟨((134602019967835713874517808182175853022953706184013005276415084238509722780261855420851649364253735827750796239303422451159958487728420226456508673328573891 : Rat) / (5005 * 2 ^ 507)), ((134602019969743086424250912388843135828540973606158904659442169860805239776256639324161289282614562382511737256395522477443376367184995219281409982080586301 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G020082P04AtanShifted : QI := ⟨((134602019967835713874517808182175853022953706184013005276415084238509722780261855420851649364253735827750796239303422451159958487728420226456508673328573891 : Rat) / (5005 * 2 ^ 507)), ((134602019969743086424250912388843135828540973606158904659442169860805239776256639324161289282614562382511737256395522477443376367184995219281409982080586301 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G020082P04AtanPositive : QI := ⟨((60261915488140844329298107639245185433308930374521543401424369492835368684917255743708216369443098170938154224755376727947877266107754442739614143994441248140675644889719 : Rat) / (95462799072265625 * 2 ^ 507)), ((60261915488177224573748074623076213502683272656988890832367046674540474697827481856333246423440219602078348770059301979383522142703327399059072648192893100958753150756233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G020082P04AtanValue : QI := ⟨((1656535673239 : Rat) / 1099511627776), ((1656535673241 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_711af5b6b78bc6d2 : q11EdgeS001G020082P04AtanSeries.lo = N3.frac (134602019967835713874517808182175853022953706184013005276415084238509722780261855420851649364253735827750796239303422451159958487728420226456508673328573891) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_36123eb713f53493 : q11EdgeS001G020082P04AtanSeries.hi = N3.frac (134602019969743086424250912388843135828540973606158904659442169860805239776256639324161289282614562382511737256395522477443376367184995219281409982080586301) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P04AtanSeries_exact : atser q11EdgeS001G020082P04AtanRatio = q11EdgeS001G020082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G020082P04AtanRatio q11EdgeS001G020082P04AtanDown q11EdgeS001G020082P04AtanUp q11EdgeS001G020082P04AtanH0 q11EdgeS001G020082P04AtanP6 q11EdgeS001G020082P04AtanSeries
    q11EdgeS001G020082P04AtanDown_exact q11EdgeS001G020082P04AtanUp_exact q11EdgeS001G020082P04AtanH0_exact q11EdgeS001G020082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P04AtanDown = N3.frac (35335114701) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G020082P04AtanUp = N3.frac (70670229403) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G020082P04AtanH0 = N3.frac (969531799218485213995081188709728689460033467520350834290528015171749908549220821608460454024287822733123589414076688133) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_214734b02f4ec5e4
  have hBridge7 : q11EdgeS001G020082P04AtanP6 = N3.frac (3788593980923030217100764923386736074184704678829112195220889513715358028437050394400393929623056992038580837903952150883316401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_db8b5db13c45aae7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (35335114701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35335114701 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G020082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (35335114701 : Int) * (969531799218485213995081188709728689460033467520350834290528015171749908549220821608460454024287822733123589414076688133 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (34258517331652077195988724252865689436660692330130354781416851373947651233472978235712409454970747256112477343955229159189760543233 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanH0) = N3.frac (34258517331652077195988724252865689436660692330130354781416851373947651233472978235712409454970747256112477343955229159189760543233) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (35335114701 : Int) * (3788593980923030217100764923386736074184704678829112195220889513715358028437050394400393929623056992038580837903952150883316401 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (133870402871433478573744460242707796563330984886238045796128034998380288600104395444255207622814840507943297724596837672677643496609511101 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanP6) = N3.frac (133870402871433478573744460242707796563330984886238045796128034998380288600104395444255207622814840507943297724596837672677643496609511101) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (133870402871433478573744460242707796563330984886238045796128034998380288600104395444255207622814840507943297724596837672677643496609511101 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (133870402871433478573744460242707796563330984886238045796128034998380288600104395444255207622814840507943297724596837672677643496609511101 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanP6) / (13 : Rat)) = N3.frac (133870402871433478573744460242707796563330984886238045796128034998380288600104395444255207622814840507943297724596837672677643496609511101) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((34258517331652077195988724252865689436660692330130354781416851373947651233472978235712409454970747256112477343955229159189760543233 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (133870402871433478573744460242707796563330984886238045796128034998380288600104395444255207622814840507943297724596837672677643496609511101 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (134602019967835713874517808182175853022953706184013005276415084238509722780261855420851649364253735827750796239303422451159958487728420226456508673328573891 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanH0) - ((q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanP6) / (13 : Rat))) = N3.frac (134602019967835713874517808182175853022953706184013005276415084238509722780261855420851649364253735827750796239303422451159958487728420226456508673328573891) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((34258517331652077195988724252865689436660692330130354781416851373947651233472978235712409454970747256112477343955229159189760543233 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (133870402871433478573744460242707796563330984886238045796128034998380288600104395444255207622814840507943297724596837672677643496609511101 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (134602019967835816954728019185954354806188093069016359041273446641804985798848804173673871444638227904260665806730613567499206427293428188242001062652121661 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanH0) + ((q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanP6) / (13 : Rat))) = N3.frac (134602019967835816954728019185954354806188093069016359041273446641804985798848804173673871444638227904260665806730613567499206427293428188242001062652121661) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((70670229403 : Int) * 549755813888 - (35335114701 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G020082P04AtanUp - q11EdgeS001G020082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((134602019967835816954728019185954354806188093069016359041273446641804985798848804173673871444638227904260665806730613567499206427293428188242001062652121661 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (134602019969743086424250912388843135828540973606158904659442169860805239776256639324161289282614562382511737256395522477443376367184995219281409982080586301 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanH0) + ((q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G020082P04AtanUp - q11EdgeS001G020082P04AtanDown)) = N3.frac (134602019969743086424250912388843135828540973606158904659442169860805239776256639324161289282614562382511737256395522477443376367184995219281409982080586301) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G020082P04AtanSeries.lo = N3.frac (134602019967835713874517808182175853022953706184013005276415084238509722780261855420851649364253735827750796239303422451159958487728420226456508673328573891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_711af5b6b78bc6d2
  have hBridge52 : q11EdgeS001G020082P04AtanSeries.hi = N3.frac (134602019969743086424250912388843135828540973606158904659442169860805239776256639324161289282614562382511737256395522477443376367184995219281409982080586301) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_36123eb713f53493
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (134602019967835713874517808182175853022953706184013005276415084238509722780261855420851649364253735827750796239303422451159958487728420226456508673328573891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (134602019967835713874517808182175853022953706184013005276415084238509722780261855420851649364253735827750796239303422451159958487728420226456508673328573891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanH0) - ((q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanP6) / (13 : Rat))) = q11EdgeS001G020082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (134602019969743086424250912388843135828540973606158904659442169860805239776256639324161289282614562382511737256395522477443376367184995219281409982080586301 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (134602019969743086424250912388843135828540973606158904659442169860805239776256639324161289282614562382511737256395522477443376367184995219281409982080586301 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanH0) + ((q11EdgeS001G020082P04AtanDown * q11EdgeS001G020082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G020082P04AtanUp - q11EdgeS001G020082P04AtanDown)) = q11EdgeS001G020082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d19779ba470d6386 : q11EdgeS001G020082P04AtanShifted.lo = N3.frac (134602019967835713874517808182175853022953706184013005276415084238509722780261855420851649364253735827750796239303422451159958487728420226456508673328573891) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40fc87767fa0a281 : q11EdgeS001G020082P04AtanShifted.hi = N3.frac (134602019969743086424250912388843135828540973606158904659442169860805239776256639324161289282614562382511737256395522477443376367184995219281409982080586301) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P04AtanShifted_exact : atanS q11EdgeS001G020082P04AtanReduced = q11EdgeS001G020082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G020082P04AtanReduced q11EdgeS001G020082P04AtanRatio q11EdgeS001G020082P04AtanIndex q11EdgeS001G020082P04AtanSeries q11EdgeS001G020082P04AtanShifted
    q11EdgeS001G020082P04AtanIndex_exact q11EdgeS001G020082P04AtanRatio_exact q11EdgeS001G020082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P04AtanSeries.lo = N3.frac (134602019967835713874517808182175853022953706184013005276415084238509722780261855420851649364253735827750796239303422451159958487728420226456508673328573891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_711af5b6b78bc6d2
  have hBridge5 : q11EdgeS001G020082P04AtanSeries.hi = N3.frac (134602019969743086424250912388843135828540973606158904659442169860805239776256639324161289282614562382511737256395522477443376367184995219281409982080586301) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_36123eb713f53493
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (134602019967835713874517808182175853022953706184013005276415084238509722780261855420851649364253735827750796239303422451159958487728420226456508673328573891 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (134602019967835713874517808182175853022953706184013005276415084238509722780261855420851649364253735827750796239303422451159958487728420226456508673328573891 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G020082P04AtanSeries.lo) = N3.frac (134602019967835713874517808182175853022953706184013005276415084238509722780261855420851649364253735827750796239303422451159958487728420226456508673328573891) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (134602019969743086424250912388843135828540973606158904659442169860805239776256639324161289282614562382511737256395522477443376367184995219281409982080586301 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (134602019969743086424250912388843135828540973606158904659442169860805239776256639324161289282614562382511737256395522477443376367184995219281409982080586301 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G020082P04AtanSeries.hi) = N3.frac (134602019969743086424250912388843135828540973606158904659442169860805239776256639324161289282614562382511737256395522477443376367184995219281409982080586301) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G020082P04AtanShifted.lo = N3.frac (134602019967835713874517808182175853022953706184013005276415084238509722780261855420851649364253735827750796239303422451159958487728420226456508673328573891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d19779ba470d6386
  have hBridge17 : q11EdgeS001G020082P04AtanShifted.hi = N3.frac (134602019969743086424250912388843135828540973606158904659442169860805239776256639324161289282614562382511737256395522477443376367184995219281409982080586301) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_40fc87767fa0a281
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (134602019967835713874517808182175853022953706184013005276415084238509722780261855420851649364253735827750796239303422451159958487728420226456508673328573891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (134602019967835713874517808182175853022953706184013005276415084238509722780261855420851649364253735827750796239303422451159958487728420226456508673328573891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G020082P04AtanSeries.lo) = q11EdgeS001G020082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (134602019969743086424250912388843135828540973606158904659442169860805239776256639324161289282614562382511737256395522477443376367184995219281409982080586301 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (134602019969743086424250912388843135828540973606158904659442169860805239776256639324161289282614562382511737256395522477443376367184995219281409982080586301 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G020082P04AtanSeries.hi) = q11EdgeS001G020082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G020082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a557199c2a08bde2 : q11EdgeS001G020082P04AtanPositive.lo = N3.frac (60261915488140844329298107639245185433308930374521543401424369492835368684917255743708216369443098170938154224755376727947877266107754442739614143994441248140675644889719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dfd72ab8a300e2e7 : q11EdgeS001G020082P04AtanPositive.hi = N3.frac (60261915488177224573748074623076213502683272656988890832367046674540474697827481856333246423440219602078348770059301979383522142703327399059072648192893100958753150756233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P04AtanPositive_exact : atanP q11EdgeS001G020082P04AtanMagnitude = q11EdgeS001G020082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G020082P04AtanMagnitude q11EdgeS001G020082P04AtanReduced q11EdgeS001G020082P04AtanShifted q11EdgeS001G020082P04AtanPositive
    q11EdgeS001G020082P04AtanReduced_exact q11EdgeS001G020082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P04AtanMagnitude = N3.frac (8272294378507347279491) (531695096850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt7 : (1 : Int) * 531695096850000000000 < (8272294378507347279491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7740599281657347279490 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G020082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G020082P04AtanShifted.lo = N3.frac (134602019967835713874517808182175853022953706184013005276415084238509722780261855420851649364253735827750796239303422451159958487728420226456508673328573891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d19779ba470d6386
  have hBridge24 : q11EdgeS001G020082P04AtanShifted.hi = N3.frac (134602019969743086424250912388843135828540973606158904659442169860805239776256639324161289282614562382511737256395522477443376367184995219281409982080586301) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_40fc87767fa0a281
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (134602019969743086424250912388843135828540973606158904659442169860805239776256639324161289282614562382511737256395522477443376367184995219281409982080586301 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60261915488140844329298107639245185433308930374521543401424369492835368684917255743708216369443098170938154224755376727947877266107754442739614143994441248140675644889719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082P04AtanShifted.hi) = N3.frac (60261915488140844329298107639245185433308930374521543401424369492835368684917255743708216369443098170938154224755376727947877266107754442739614143994441248140675644889719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (134602019967835713874517808182175853022953706184013005276415084238509722780261855420851649364253735827750796239303422451159958487728420226456508673328573891 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60261915488177224573748074623076213502683272656988890832367046674540474697827481856333246423440219602078348770059301979383522142703327399059072648192893100958753150756233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082P04AtanShifted.lo) = N3.frac (60261915488177224573748074623076213502683272656988890832367046674540474697827481856333246423440219602078348770059301979383522142703327399059072648192893100958753150756233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G020082P04AtanPositive.lo = N3.frac (60261915488140844329298107639245185433308930374521543401424369492835368684917255743708216369443098170938154224755376727947877266107754442739614143994441248140675644889719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a557199c2a08bde2
  have hBridge46 : q11EdgeS001G020082P04AtanPositive.hi = N3.frac (60261915488177224573748074623076213502683272656988890832367046674540474697827481856333246423440219602078348770059301979383522142703327399059072648192893100958753150756233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dfd72ab8a300e2e7
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60261915488140844329298107639245185433308930374521543401424369492835368684917255743708216369443098170938154224755376727947877266107754442739614143994441248140675644889719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60261915488140844329298107639245185433308930374521543401424369492835368684917255743708216369443098170938154224755376727947877266107754442739614143994441248140675644889719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082P04AtanShifted.hi) = q11EdgeS001G020082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60261915488177224573748074623076213502683272656988890832367046674540474697827481856333246423440219602078348770059301979383522142703327399059072648192893100958753150756233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60261915488177224573748074623076213502683272656988890832367046674540474697827481856333246423440219602078348770059301979383522142703327399059072648192893100958753150756233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082P04AtanShifted.lo) = q11EdgeS001G020082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G020082P04AtanValue_exact : atanI q11EdgeS001G020082P04AtanArgument = q11EdgeS001G020082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G020082P04AtanArgument q11EdgeS001G020082P04AtanMagnitude q11EdgeS001G020082P04AtanPositive q11EdgeS001G020082P04AtanValue
    q11EdgeS001G020082P04AtanMagnitude_exact q11EdgeS001G020082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P04AtanArgument = N3.frac (8272294378507347279491) (531695096850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt7 : (0 : Int) * 531695096850000000000 ≤ (8272294378507347279491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8272294378507347279491 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G020082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082P04AtanPositive.lo = N3.frac (60261915488140844329298107639245185433308930374521543401424369492835368684917255743708216369443098170938154224755376727947877266107754442739614143994441248140675644889719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a557199c2a08bde2
  have hBridge10 : q11EdgeS001G020082P04AtanPositive.hi = N3.frac (60261915488177224573748074623076213502683272656988890832367046674540474697827481856333246423440219602078348770059301979383522142703327399059072648192893100958753150756233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dfd72ab8a300e2e7
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1656535673239 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60261915488140844329298107639245185433308930374521543401424369492835368684917255743708216369443098170938154224755376727947877266107754442739614143994441248140675644889719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7180967245318409013581517831547082062057896515176220090774965381208068952514166494002848532649069896102515581764515927090986304478956961660767578732211749133473697234944 rfl
  have hInt13 : (60261915488140844329298107639245185433308930374521543401424369492835368684917255743708216369443098170938154224755376727947877266107754442739614143994441248140675644889719 : Int) * 1099511627776 < ((1656535673239 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32817372580170336248664611154346799180237741767161522270953240911079894062635726443474609504682840031974114921307842850743809518304627980311667188320588250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G020082P04AtanPositive.lo) = N3.frac (1656535673239) 1099511627776 := root129_rdn_cert (1656535673239 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1656535673241 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60261915488177224573748074623076213502683272656988890832367046674540474697827481856333246423440219602078348770059301979383522142703327399059072648192893100958753150756233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7183129213901651932846133938982937704818617597553215932919998554488089985931772547821550466607160136460914926928136323129256919867737833814259642846983023354471207927807 rfl
  have hInt17 : (60261915488177224573748074623076213502683272656988890832367046674540474697827481856333246423440219602078348770059301979383522142703327399059072648192893100958753150756233 : Int) * 1099511627776 ≤ (1656535673241 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32815210611587093329399995046910943537477020684784526428808207737799873029218120389655907570724749791615715576144222454705538902915847108158175124205816976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G020082P04AtanPositive.hi) = N3.frac (1656535673241) 1099511627776 := root129_rup_cert (1656535673241 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G020082P04AtanValue.lo = N3.frac (1656535673239) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G020082P04AtanValue.hi = N3.frac (1656535673241) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1656535673239 : Int) * 1099511627776 = (1656535673239 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G020082P04AtanPositive.lo) = q11EdgeS001G020082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1656535673241 : Int) * 1099511627776 = (1656535673241 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G020082P04AtanPositive.hi) = q11EdgeS001G020082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G020082P04 : EV := ⟨⟨((-181419565383 : Rat) / 274877906944), ((-725678260195 : Rat) / 1099511627776)⟩, ⟨((8648025211 : Rat) / 17179869184), ((553473614313 : Rat) / 1099511627776)⟩, ⟨((1656535673239 : Rat) / 1099511627776), ((1656535673241 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G020082P04AtU_exact : edge q11EdgeS001G020082P04U q11EdgeS001G020082Y = q11EdgeS001G020082P04 := by
  refine q11Edge082_exact q11EdgeS001G020082P04U q11EdgeS001G020082Y q11EdgeS001G020082P04LogArgument q11EdgeS001G020082P04AtanArgument q11EdgeS001G020082P04LogValue q11EdgeS001G020082P04AtanValue q11EdgeS001G020082P04
    q11EdgeS001G020082P04LogArgument_exact q11EdgeS001G020082P04AtanArgument_exact q11EdgeS001G020082P04LogValue_exact q11EdgeS001G020082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P04U = N3.frac (8272294378507347279491) (5010781627963400045000) := rfl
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
  have hInt18 : (0 : Int) * 5010781627963400045000 ≤ (8272294378507347279491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8272294378507347279491 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G020082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002156325592680009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002156325592680008 rfl
  have hInt22 : (0 : Int) * 1002156325592680009 ≤ (106339019370000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106339019370000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G020082P04LogValue.lo = N3.frac (8648025211) (8589934592) := rfl
  have hBridge25 : q11EdgeS001G020082P04LogValue.hi = N3.frac (553473614313) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (8648025211 : Int) * (17179869184 : Int) = (8648025211 : Int) * 2 * 8589934592 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P04LogValue.lo) = N3.frac (8648025211) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (553473614313 : Int) * (1099511627776 : Int) = (553473614313 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P04LogValue.hi) = N3.frac (553473614313) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G020082P04AtanValue.lo = N3.frac (1656535673239) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G020082P04AtanValue.hi = N3.frac (1656535673241) (1099511627776) := rfl
  have hInt38 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((8648025211 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-8531843973 : Int) * 17179869184 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P04LogValue.lo) - (1 : Rat)) = N3.frac (-8531843973) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86084572878001769112959713280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8272294378507347279491 : Int) * (-8531843973 : Int) * (86084572878001769112959713280000 : Int) = (-70577924936149691622743234857743 : Int) * 5010781627963400045000 * 17179869184 := rfl
  have hBridge47 : (q11EdgeS001G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P04LogValue.lo) - (1 : Rat))) = N3.frac (-70577924936149691622743234857743) (86084572878001769112959713280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (106339019370000000 : Int) * (1656535673239 : Int) * (8608457287800176911295971328 : Int) = (1376206086278578215933046875 : Int) * 1002156325592680009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G020082Y * q11EdgeS001G020082P04AtanValue.lo) = N3.frac (1376206086278578215933046875) (8608457287800176911295971328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86084572878001769112959713280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86084572878001769112959713280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-70577924936149691622743234857743 : Int) * 8608457287800176911295971328 + (1376206086278578215933046875 : Int) * 86084572878001769112959713280000) * (86084572878001769112959713280000 : Int) = (-56815864073363909463412766107743 : Int) * 86084572878001769112959713280000 * 8608457287800176911295971328 := rfl
  have hBridge57 : ((q11EdgeS001G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P04AtanValue.lo)) = N3.frac (-56815864073363909463412766107743) (86084572878001769112959713280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((553473614313 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-546038013463 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P04LogValue.hi) - (1 : Rat)) = N3.frac (-546038013463) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5509412664192113223229421649920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8272294378507347279491 : Int) * (-546038013463 : Int) * (5509412664192113223229421649920000 : Int) = (-4516987189221294111643123081787333 : Int) * 5010781627963400045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4516987189221294111643123081787333) (5509412664192113223229421649920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (106339019370000000 : Int) * (1656535673241 : Int) * (8608457287800176911295971328 : Int) = (1376206086280239763110703125 : Int) * 1002156325592680009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G020082Y * q11EdgeS001G020082P04AtanValue.hi) = N3.frac (1376206086280239763110703125) (8608457287800176911295971328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5509412664192113223229421649920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5509412664192113223229421649920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4516987189221294111643123081787333 : Int) * 8608457287800176911295971328 + (1376206086280239763110703125 : Int) * 5509412664192113223229421649920000) * (5509412664192113223229421649920000 : Int) = (-3636215294001940663252273081787333 : Int) * 5509412664192113223229421649920000 * 8608457287800176911295971328 := rfl
  have hBridge77 : ((q11EdgeS001G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P04AtanValue.hi)) = N3.frac (-3636215294001940663252273081787333) (5509412664192113223229421649920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86084572878001769112959713280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-725678261532 : Int) * 86084572878001769112959713280000 ≤ (-56815864073363909463412766107743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28771757784997284880303817490432 rfl
  have hInt80 : (-56815864073363909463412766107743 : Int) * 1099511627776 < ((-725678261532 : Int)+1) * 86084572878001769112959713280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57312815093004484232655895789567 rfl
  have hBridge81 : (rdn ((q11EdgeS001G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P04AtanValue.lo))) = N3.frac (-725678261532) 1099511627776 := root129_rdn_cert (-725678261532 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5509412664192113223229421649920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-725678260195 : Int)-1) * 5509412664192113223229421649920000 < (-3636215294001940663252273081787333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 681723782300633185182896296558591 rfl
  have hInt84 : (-3636215294001940663252273081787333 : Int) * 1099511627776 ≤ (-725678260195 : Int) * 5509412664192113223229421649920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4827688881891480038046525353361408 rfl
  have hBridge85 : (rup ((q11EdgeS001G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P04AtanValue.hi))) = N3.frac (-725678260195) 1099511627776 := root129_rup_cert (-725678260195 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G020082P04.g.lo = N3.frac (-181419565383) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-725678261532 : Int) * 274877906944 = (-181419565383 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P04AtanValue.lo))) = q11EdgeS001G020082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G020082P04.g.hi = N3.frac (-725678260195) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-725678260195 : Int) * 1099511627776 = (-725678260195 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P04AtanValue.hi))) = q11EdgeS001G020082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G020082P04.l.lo = N3.frac (8648025211) (17179869184) := rfl
  have hInt97 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (8648025211 : Int) * 17179869184 = (8648025211 : Int) * 17179869184 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P04LogValue.lo) = q11EdgeS001G020082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G020082P04.l.hi = N3.frac (553473614313) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (553473614313 : Int) * 1099511627776 = (553473614313 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P04LogValue.hi) = q11EdgeS001G020082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G020082P04.a.lo = N3.frac (1656535673239) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1656535673239 : Int) * 1099511627776 = (1656535673239 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G020082P04AtanValue.lo = q11EdgeS001G020082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G020082P04.a.hi = N3.frac (1656535673241) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1656535673241 : Int) * 1099511627776 = (1656535673241 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G020082P04AtanValue.hi = q11EdgeS001G020082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G020082P04_exact : edge (q11EdgeS001G020082X - pinnedEdge 4) q11EdgeS001G020082Y = q11EdgeS001G020082P04 := by
  rw [q11EdgeS001G020082P04U_exact]
  exact q11EdgeS001G020082P04AtU_exact

end Li2Lean.P0.Q11Data
end
