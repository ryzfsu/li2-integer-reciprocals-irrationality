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
def q11EdgeS001G020082F01U : Rat := ((19546553041424997380741 : Rat) / 5010781627963400045000)
def q11EdgeS001G020082F01LogArgument : Rat := ((382350435477255146250983179540398710517709081 : Rat) / 25107932523135541619802086076706002025000000)
def q11EdgeS001G020082F01AtanArgument : Rat := ((19546553041424997380741 : Rat) / 531695096850000000000)
theorem q11EdgeS001G020082F01U_exact : q11EdgeS001G020082X + frequencyEdge 1 = q11EdgeS001G020082F01U := by
  have hBridge1 : q11EdgeS001G020082X = N3.frac (12030380599479897313241) (5010781627963400045000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030380599479897313241 : Int) * 2 + (3 : Int) * 5010781627963400045000) * (5010781627963400045000 : Int) = (19546553041424997380741 : Int) * 5010781627963400045000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G020082X + frequencyEdge 1) = N3.frac (19546553041424997380741) (5010781627963400045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G020082F01U = N3.frac (19546553041424997380741) (5010781627963400045000) := rfl
  have hInt9 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19546553041424997380741 : Int) * 5010781627963400045000 = (19546553041424997380741 : Int) * 5010781627963400045000 := rfl
  have hBridge12 : (q11EdgeS001G020082X + frequencyEdge 1) = q11EdgeS001G020082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G020082F01LogArgument_exact : q11EdgeS001G020082F01U ^ 2 + q11EdgeS001G020082Y ^ 2 = q11EdgeS001G020082F01LogArgument := by
  have hBridge1 : q11EdgeS001G020082F01U = N3.frac (19546553041424997380741) (5010781627963400045000) := rfl
  have hInt2 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19546553041424997380741 : Int) * (19546553041424997380741 : Int) * (25107932523135541619802086076706002025000000 : Int) = (382067735801240815371060679540398710517709081 : Int) * 5010781627963400045000 * 5010781627963400045000 := rfl
  have hBridge6 : (q11EdgeS001G020082F01U * q11EdgeS001G020082F01U) = N3.frac (382067735801240815371060679540398710517709081) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F01U ^ 2) = (q11EdgeS001G020082F01U * q11EdgeS001G020082F01U) := pow_two q11EdgeS001G020082F01U
  have hBridge8 : (q11EdgeS001G020082F01U ^ 2) = N3.frac (382067735801240815371060679540398710517709081) (25107932523135541619802086076706002025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((382067735801240815371060679540398710517709081 : Int) * 1004317300925421664792083443068240081 + (11307987040573235196900000000000000 : Int) * 25107932523135541619802086076706002025000000) * (25107932523135541619802086076706002025000000 : Int) = (382350435477255146250983179540398710517709081 : Int) * 25107932523135541619802086076706002025000000 * 1004317300925421664792083443068240081 := rfl
  have hBridge21 : ((q11EdgeS001G020082F01U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = N3.frac (382350435477255146250983179540398710517709081) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G020082F01LogArgument = N3.frac (382350435477255146250983179540398710517709081) (25107932523135541619802086076706002025000000) := rfl
  have hInt23 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (382350435477255146250983179540398710517709081 : Int) * 25107932523135541619802086076706002025000000 = (382350435477255146250983179540398710517709081 : Int) * 25107932523135541619802086076706002025000000 := rfl
  have hBridge26 : ((q11EdgeS001G020082F01U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = q11EdgeS001G020082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G020082F01AtanArgument_exact : q11EdgeS001G020082F01U / q11EdgeS001G020082Y = q11EdgeS001G020082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G020082F01U = N3.frac (19546553041424997380741) (5010781627963400045000) := rfl
  have hBridge2 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (106339019370000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19546553041424997380741 : Int) * 1002156325592680009 * (531695096850000000000 : Int) = (19546553041424997380741 : Int) * 5010781627963400045000 * (106339019370000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G020082F01U / q11EdgeS001G020082Y) = N3.frac (19546553041424997380741) (531695096850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G020082F01AtanArgument = N3.frac (19546553041424997380741) (531695096850000000000) := rfl
  have hInt10 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19546553041424997380741 : Int) * 531695096850000000000 = (19546553041424997380741 : Int) * 531695096850000000000 := rfl
  have hBridge13 : (q11EdgeS001G020082F01U / q11EdgeS001G020082Y) = q11EdgeS001G020082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G020082F01LogK : Int := 4
def q11EdgeS001G020082F01LogDown : Rat := ((1046478909865 : Rat) / 1099511627776)
def q11EdgeS001G020082F01LogUp : Rat := ((523239454933 : Rat) / 549755813888)
def q11EdgeS001G020082F01LogY : Rat := ((-53032717911 : Rat) / 2145990537641)
theorem q11EdgeS001G020082F01LogK_exact : logRed q11EdgeS001G020082F01LogArgument = q11EdgeS001G020082F01LogK := by
  have hBridge1 : q11EdgeS001G020082F01LogArgument = N3.frac (382350435477255146250983179540398710517709081) (25107932523135541619802086076706002025000000) := rfl
  have hInt2 : (25107932523135541619802086076706002025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8927039686302209152814634434928290811414679 : Int) * 382350435477255146250983179540398710517709081 + (135943391931425052227920295411606114414842631 : Int) * 25107932523135541619802086076706002025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G020082F01LogArgument.num = (382350435477255146250983179540398710517709081 : Int) ∧ q11EdgeS001G020082F01LogArgument.den = (25107932523135541619802086076706002025000000 : Nat) := N3.canonical hInt2 (-8927039686302209152814634434928290811414679) (135943391931425052227920295411606114414842631) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 382350435477255146250983179540398710517709081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (382350435477255146250983179540398710517709081 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 382350435477255146250983179540398710517709081 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25107932523135541619802086076706002025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25107932523135541619802086076706002025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25107932523135541619802086076706002025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (401726920370168665916833377227296032400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (382350435477255146250983179540398710517709081 : Int) * 1 * (401726920370168665916833377227296032400000000 : Int) = (382350435477255146250983179540398710517709081 : Int) * 25107932523135541619802086076706002025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G020082F01LogArgument / pow2z (4 : Int)) = N3.frac (382350435477255146250983179540398710517709081) (401726920370168665916833377227296032400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (401726920370168665916833377227296032400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401726920370168665916833377227296032399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (382350435477255146250983179540398710517709081 : Int) * 3 ≤ (4 : Int) * 401726920370168665916833377227296032400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 459856375048909224914383970287987998046872757 rfl
  have hBridge42 : (q11EdgeS001G020082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (401726920370168665916833377227296032400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401726920370168665916833377227296032399999999 rfl
  have hInt45 : (2 : Int) * 401726920370168665916833377227296032400000000 ≤ (382350435477255146250983179540398710517709081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343597465691428106919282784166604066753127243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G020082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G020082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G020082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 382350435477255146250983179540398710517709081 : Int) - (Nat.log2 25107932523135541619802086076706002025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G020082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G020082F01LogDown_exact : rdn (q11EdgeS001G020082F01LogArgument / pow2z q11EdgeS001G020082F01LogK) = q11EdgeS001G020082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G020082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G020082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F01LogArgument = N3.frac (382350435477255146250983179540398710517709081) (25107932523135541619802086076706002025000000) := rfl
  have hInt10 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (401726920370168665916833377227296032400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382350435477255146250983179540398710517709081 : Int) * 1 * (401726920370168665916833377227296032400000000 : Int) = (382350435477255146250983179540398710517709081 : Int) * 25107932523135541619802086076706002025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F01LogArgument / pow2z q11EdgeS001G020082F01LogK) = N3.frac (382350435477255146250983179540398710517709081) (401726920370168665916833377227296032400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (401726920370168665916833377227296032400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1046478909865 : Int) * 401726920370168665916833377227296032400000000 ≤ (382350435477255146250983179540398710517709081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61497504062286223192777445786003698727033856 rfl
  have hInt18 : (382350435477255146250983179540398710517709081 : Int) * 1099511627776 < ((1046478909865 : Int)+1) * 401726920370168665916833377227296032400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340229416307882442724055931441292333672966143 rfl
  have hBridge19 : (rdn (q11EdgeS001G020082F01LogArgument / pow2z q11EdgeS001G020082F01LogK)) = N3.frac (1046478909865) 1099511627776 := root129_rdn_cert (1046478909865 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082F01LogDown = N3.frac (1046478909865) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046478909865 : Int) * 1099511627776 = (1046478909865 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G020082F01LogArgument / pow2z q11EdgeS001G020082F01LogK)) = q11EdgeS001G020082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082F01LogUp_exact : rup (q11EdgeS001G020082F01LogArgument / pow2z q11EdgeS001G020082F01LogK) = q11EdgeS001G020082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G020082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G020082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F01LogArgument = N3.frac (382350435477255146250983179540398710517709081) (25107932523135541619802086076706002025000000) := rfl
  have hInt10 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (401726920370168665916833377227296032400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382350435477255146250983179540398710517709081 : Int) * 1 * (401726920370168665916833377227296032400000000 : Int) = (382350435477255146250983179540398710517709081 : Int) * 25107932523135541619802086076706002025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F01LogArgument / pow2z q11EdgeS001G020082F01LogK) = N3.frac (382350435477255146250983179540398710517709081) (401726920370168665916833377227296032400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (401726920370168665916833377227296032400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1046478909866 : Int)-1) * 401726920370168665916833377227296032400000000 < (382350435477255146250983179540398710517709081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61497504062286223192777445786003698727033855 rfl
  have hInt18 : (382350435477255146250983179540398710517709081 : Int) * 1099511627776 ≤ (1046478909866 : Int) * 401726920370168665916833377227296032400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 340229416307882442724055931441292333672966144 rfl
  have hBridge19 : (rup (q11EdgeS001G020082F01LogArgument / pow2z q11EdgeS001G020082F01LogK)) = N3.frac (1046478909866) 1099511627776 := root129_rup_cert (1046478909866 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082F01LogUp = N3.frac (523239454933) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046478909866 : Int) * 549755813888 = (523239454933 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G020082F01LogArgument / pow2z q11EdgeS001G020082F01LogK)) = q11EdgeS001G020082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082F01LogY_exact : logCoordinate q11EdgeS001G020082F01LogDown = q11EdgeS001G020082F01LogY := by
  have hBridge1 : q11EdgeS001G020082F01LogDown = N3.frac (1046478909865) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1046478909865 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-53032717911 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G020082F01LogDown - (1 : Rat)) = N3.frac (-53032717911) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1046478909865 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2145990537641 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G020082F01LogDown + (1 : Rat)) = N3.frac (2145990537641) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-53032717911 : Int) * 1099511627776 * (2145990537641 : Int) = (-53032717911 : Int) * 1099511627776 * (2145990537641 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G020082F01LogDown - (1 : Rat)) / (q11EdgeS001G020082F01LogDown + (1 : Rat))) = N3.frac (-53032717911) (2145990537641) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G020082F01LogDown = ((q11EdgeS001G020082F01LogDown - (1 : Rat)) / (q11EdgeS001G020082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G020082F01LogDown = N3.frac (-53032717911) (2145990537641) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G020082F01LogY = N3.frac (-53032717911) (2145990537641) := rfl
  have hInt23 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-53032717911 : Int) * 2145990537641 = (-53032717911 : Int) * 2145990537641 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G020082F01LogDown = q11EdgeS001G020082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G020082F01LogH0 : Rat := ((797677217949242538422896671092075275087106163508759950143982867568423006466413432297262284188234050613148602872025950677677772 : Rat) / 797514809416560443006577995690851066030735235738972340309567014713332138468945765325561446563890814849402744559548406260034385)
def q11EdgeS001G020082F01LogH1 : Rat := ((173237667246935616184345004082767609024009560273622625671856983824626631603196343840673401938337481441 : Rat) / 519522553345785585944916995293826304095950524710314705371732928130501102449663155450725214917186578755)
def q11EdgeS001G020082F01LogH2 : Rat := ((7523969689401375370667727874185383109042480436807857685380936212779059938912 : Rat) / 37603437334756708544685109758456972928797214871453485085994973894430343188785)
def q11EdgeS001G020082F01LogH3 : Rat := ((233405043950640718588997902516805665762210425625111 : Rat) / 1633059227495551065094653499379336815025623178620397)
def q11EdgeS001G020082F01LogH4 : Rat := ((50683341486613039918128980 : Rat) / 455922263376826115546643219)
def q11EdgeS001G020082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082F01LogP1 : Rat := ((2812469169027700203921 : Rat) / 4605275387644708237844881)
def q11EdgeS001G020082F01LogP2 : Rat := ((7909982826731362500006418124595264983774241 : Rat) / 21208561396046117728501993498432945649683417904161)
def q11EdgeS001G020082F01LogP3 : Rat := ((22246582827720534213942880028683333516110417294517306231926998961 : Rat) / 97671265804562879336844440931057072542330428237541519703883049076442449841)
def q11EdgeS001G020082F01LogP4 : Rat := ((62567828319185075905797275617062986396445480108084629012036782534395515401005255126081 : Rat) / 449803076489857650168759303284698098784372748666939138849985219160607015107933467922705813781113921)
def q11EdgeS001G020082F01LogP5 : Rat := ((175970088120726258793315131316315547891748209823673595487709074116304120756947438622157761952074074265563601 : Rat) / 2071467037445611540276825962833379392287623988932395689115758479774888671347911078767692068997118999608838297557268587688401)
def q11EdgeS001G020082F01LogP6 : Rat := ((494910447510630160069854407163518113649961623471009180673861743441994066658711340694158598671561990751219373107170979055695079521 : Rat) / 9539676163865574041065342114701951579549972929999636147188578701053244239452946777240142456909719249310987030666843975774387298068738555693800925281)
theorem q11EdgeS001G020082F01LogH6_exact : hsum (q11EdgeS001G020082F01LogY ^ 2) 6 0 = q11EdgeS001G020082F01LogH6 := by
  have hBridge1 : q11EdgeS001G020082F01LogY = N3.frac (-53032717911) (2145990537641) := rfl
  have hInt2 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53032717911 : Int) * (-53032717911 : Int) * (4605275387644708237844881 : Int) = (2812469169027700203921 : Int) * 2145990537641 * 2145990537641 := rfl
  have hBridge6 : (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) = N3.frac (2812469169027700203921) (4605275387644708237844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F01LogY ^ 2) = (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) := pow_two q11EdgeS001G020082F01LogY
  have hBridge8 : (q11EdgeS001G020082F01LogY ^ 2) = N3.frac (2812469169027700203921) (4605275387644708237844881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G020082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G020082F01LogH5_exact : hsum (q11EdgeS001G020082F01LogY ^ 2) 5 1 = q11EdgeS001G020082F01LogH5 := by
  have hBridge1 : q11EdgeS001G020082F01LogY = N3.frac (-53032717911) (2145990537641) := rfl
  have hInt2 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53032717911 : Int) * (-53032717911 : Int) * (4605275387644708237844881 : Int) = (2812469169027700203921 : Int) * 2145990537641 * 2145990537641 := rfl
  have hBridge6 : (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) = N3.frac (2812469169027700203921) (4605275387644708237844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F01LogY ^ 2) = (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) := pow_two q11EdgeS001G020082F01LogY
  have hBridge8 : (q11EdgeS001G020082F01LogY ^ 2) = N3.frac (2812469169027700203921) (4605275387644708237844881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2812469169027700203921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4605275387644708237844881 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G020082F01LogY ^ 2) * q11EdgeS001G020082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082F01LogY ^ 2) * q11EdgeS001G020082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082F01LogY ^ 2) * q11EdgeS001G020082F01LogH6)) = q11EdgeS001G020082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F01LogY ^ 2) 5 0 q11EdgeS001G020082F01LogH6 q11EdgeS001G020082F01LogH5 q11EdgeS001G020082F01LogH6_exact hBridge32
theorem q11EdgeS001G020082F01LogH4_exact : hsum (q11EdgeS001G020082F01LogY ^ 2) 4 2 = q11EdgeS001G020082F01LogH4 := by
  have hBridge1 : q11EdgeS001G020082F01LogY = N3.frac (-53032717911) (2145990537641) := rfl
  have hInt2 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53032717911 : Int) * (-53032717911 : Int) * (4605275387644708237844881 : Int) = (2812469169027700203921 : Int) * 2145990537641 * 2145990537641 := rfl
  have hBridge6 : (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) = N3.frac (2812469169027700203921) (4605275387644708237844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F01LogY ^ 2) = (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) := pow_two q11EdgeS001G020082F01LogY
  have hBridge8 : (q11EdgeS001G020082F01LogY ^ 2) = N3.frac (2812469169027700203921) (4605275387644708237844881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F01LogH4 = N3.frac (50683341486613039918128980) (455922263376826115546643219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50658029264091790616293691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2812469169027700203921 : Int) * (1 : Int) * (50658029264091790616293691 : Int) = (2812469169027700203921 : Int) * 4605275387644708237844881 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G020082F01LogY ^ 2) * q11EdgeS001G020082F01LogH5) = N3.frac (2812469169027700203921) (50658029264091790616293691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50658029264091790616293691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (455922263376826115546643219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50658029264091790616293691 + (2812469169027700203921 : Int) * 9) * (455922263376826115546643219 : Int) = (50683341486613039918128980 : Int) * 9 * 50658029264091790616293691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082F01LogY ^ 2) * q11EdgeS001G020082F01LogH5)) = N3.frac (50683341486613039918128980) (455922263376826115546643219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (455922263376826115546643219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (455922263376826115546643219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50683341486613039918128980 : Int) * 455922263376826115546643219 = (50683341486613039918128980 : Int) * 455922263376826115546643219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082F01LogY ^ 2) * q11EdgeS001G020082F01LogH5)) = q11EdgeS001G020082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F01LogY ^ 2) 4 1 q11EdgeS001G020082F01LogH5 q11EdgeS001G020082F01LogH4 q11EdgeS001G020082F01LogH5_exact hBridge32
theorem q11EdgeS001G020082F01LogH3_exact : hsum (q11EdgeS001G020082F01LogY ^ 2) 3 3 = q11EdgeS001G020082F01LogH3 := by
  have hBridge1 : q11EdgeS001G020082F01LogY = N3.frac (-53032717911) (2145990537641) := rfl
  have hInt2 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53032717911 : Int) * (-53032717911 : Int) * (4605275387644708237844881 : Int) = (2812469169027700203921 : Int) * 2145990537641 * 2145990537641 := rfl
  have hBridge6 : (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) = N3.frac (2812469169027700203921) (4605275387644708237844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F01LogY ^ 2) = (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) := pow_two q11EdgeS001G020082F01LogY
  have hBridge8 : (q11EdgeS001G020082F01LogY ^ 2) = N3.frac (2812469169027700203921) (4605275387644708237844881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F01LogH3 = N3.frac (233405043950640718588997902516805665762210425625111) (1633059227495551065094653499379336815025623178620397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F01LogH4 = N3.frac (50683341486613039918128980) (455922263376826115546643219) := rfl
  have hInt19 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (455922263376826115546643219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233294175356507295013521928482762402146517596945771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2812469169027700203921 : Int) * (50683341486613039918128980 : Int) * (233294175356507295013521928482762402146517596945771 : Int) = (15838370590489082210853433434751945098975525620 : Int) * 4605275387644708237844881 * 455922263376826115546643219 := rfl
  have hBridge23 : ((q11EdgeS001G020082F01LogY ^ 2) * q11EdgeS001G020082F01LogH4) = N3.frac (15838370590489082210853433434751945098975525620) (233294175356507295013521928482762402146517596945771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (233294175356507295013521928482762402146517596945771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1633059227495551065094653499379336815025623178620397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 233294175356507295013521928482762402146517596945771 + (15838370590489082210853433434751945098975525620 : Int) * 7) * (1633059227495551065094653499379336815025623178620397 : Int) = (233405043950640718588997902516805665762210425625111 : Int) * 7 * 233294175356507295013521928482762402146517596945771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082F01LogY ^ 2) * q11EdgeS001G020082F01LogH4)) = N3.frac (233405043950640718588997902516805665762210425625111) (1633059227495551065094653499379336815025623178620397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1633059227495551065094653499379336815025623178620397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1633059227495551065094653499379336815025623178620397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (233405043950640718588997902516805665762210425625111 : Int) * 1633059227495551065094653499379336815025623178620397 = (233405043950640718588997902516805665762210425625111 : Int) * 1633059227495551065094653499379336815025623178620397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082F01LogY ^ 2) * q11EdgeS001G020082F01LogH4)) = q11EdgeS001G020082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F01LogY ^ 2) 3 2 q11EdgeS001G020082F01LogH4 q11EdgeS001G020082F01LogH3 q11EdgeS001G020082F01LogH4_exact hBridge32
theorem q11EdgeS001G020082F01LogH2_exact : hsum (q11EdgeS001G020082F01LogY ^ 2) 2 4 = q11EdgeS001G020082F01LogH2 := by
  have hBridge1 : q11EdgeS001G020082F01LogY = N3.frac (-53032717911) (2145990537641) := rfl
  have hInt2 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53032717911 : Int) * (-53032717911 : Int) * (4605275387644708237844881 : Int) = (2812469169027700203921 : Int) * 2145990537641 * 2145990537641 := rfl
  have hBridge6 : (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) = N3.frac (2812469169027700203921) (4605275387644708237844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F01LogY ^ 2) = (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) := pow_two q11EdgeS001G020082F01LogY
  have hBridge8 : (q11EdgeS001G020082F01LogY ^ 2) = N3.frac (2812469169027700203921) (4605275387644708237844881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F01LogH2 = N3.frac (7523969689401375370667727874185383109042480436807857685380936212779059938912) (37603437334756708544685109758456972928797214871453485085994973894430343188785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F01LogH3 = N3.frac (233405043950640718588997902516805665762210425625111) (1633059227495551065094653499379336815025623178620397) := rfl
  have hInt19 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1633059227495551065094653499379336815025623178620397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7520687466951341708937021951691394585759442974290697017198994778886068637757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2812469169027700203921 : Int) * (233405043950640718588997902516805665762210425625111 : Int) * (7520687466951341708937021951691394585759442974290697017198994778886068637757 : Int) = (656444490006732346141184498797704656607492503432133636388286778598260231 : Int) * 4605275387644708237844881 * 1633059227495551065094653499379336815025623178620397 := rfl
  have hBridge23 : ((q11EdgeS001G020082F01LogY ^ 2) * q11EdgeS001G020082F01LogH3) = N3.frac (656444490006732346141184498797704656607492503432133636388286778598260231) (7520687466951341708937021951691394585759442974290697017198994778886068637757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7520687466951341708937021951691394585759442974290697017198994778886068637757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37603437334756708544685109758456972928797214871453485085994973894430343188785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7520687466951341708937021951691394585759442974290697017198994778886068637757 + (656444490006732346141184498797704656607492503432133636388286778598260231 : Int) * 5) * (37603437334756708544685109758456972928797214871453485085994973894430343188785 : Int) = (7523969689401375370667727874185383109042480436807857685380936212779059938912 : Int) * 5 * 7520687466951341708937021951691394585759442974290697017198994778886068637757 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082F01LogY ^ 2) * q11EdgeS001G020082F01LogH3)) = N3.frac (7523969689401375370667727874185383109042480436807857685380936212779059938912) (37603437334756708544685109758456972928797214871453485085994973894430343188785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37603437334756708544685109758456972928797214871453485085994973894430343188785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37603437334756708544685109758456972928797214871453485085994973894430343188785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7523969689401375370667727874185383109042480436807857685380936212779059938912 : Int) * 37603437334756708544685109758456972928797214871453485085994973894430343188785 = (7523969689401375370667727874185383109042480436807857685380936212779059938912 : Int) * 37603437334756708544685109758456972928797214871453485085994973894430343188785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082F01LogY ^ 2) * q11EdgeS001G020082F01LogH3)) = q11EdgeS001G020082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F01LogY ^ 2) 2 3 q11EdgeS001G020082F01LogH3 q11EdgeS001G020082F01LogH2 q11EdgeS001G020082F01LogH3_exact hBridge32
theorem q11EdgeS001G020082F01LogH1_exact : hsum (q11EdgeS001G020082F01LogY ^ 2) 1 5 = q11EdgeS001G020082F01LogH1 := by
  have hBridge1 : q11EdgeS001G020082F01LogY = N3.frac (-53032717911) (2145990537641) := rfl
  have hInt2 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53032717911 : Int) * (-53032717911 : Int) * (4605275387644708237844881 : Int) = (2812469169027700203921 : Int) * 2145990537641 * 2145990537641 := rfl
  have hBridge6 : (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) = N3.frac (2812469169027700203921) (4605275387644708237844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F01LogY ^ 2) = (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) := pow_two q11EdgeS001G020082F01LogY
  have hBridge8 : (q11EdgeS001G020082F01LogY ^ 2) = N3.frac (2812469169027700203921) (4605275387644708237844881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F01LogH1 = N3.frac (173237667246935616184345004082767609024009560273622625671856983824626631603196343840673401938337481441) (519522553345785585944916995293826304095950524710314705371732928130501102449663155450725214917186578755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F01LogH2 = N3.frac (7523969689401375370667727874185383109042480436807857685380936212779059938912) (37603437334756708544685109758456972928797214871453485085994973894430343188785) := rfl
  have hInt19 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37603437334756708544685109758456972928797214871453485085994973894430343188785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (173174184448595195314972331764608768031983508236771568457244309376833700816554385150241738305728859585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2812469169027700203921 : Int) * (7523969689401375370667727874185383109042480436807857685380936212779059938912 : Int) * (173174184448595195314972331764608768031983508236771568457244309376833700816554385150241738305728859585 : Int) = (21160932780140289790890772719613664008684012283685738204224815930976928880652896810554544202873952 : Int) * 4605275387644708237844881 * 37603437334756708544685109758456972928797214871453485085994973894430343188785 := rfl
  have hBridge23 : ((q11EdgeS001G020082F01LogY ^ 2) * q11EdgeS001G020082F01LogH2) = N3.frac (21160932780140289790890772719613664008684012283685738204224815930976928880652896810554544202873952) (173174184448595195314972331764608768031983508236771568457244309376833700816554385150241738305728859585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (173174184448595195314972331764608768031983508236771568457244309376833700816554385150241738305728859585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (519522553345785585944916995293826304095950524710314705371732928130501102449663155450725214917186578755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 173174184448595195314972331764608768031983508236771568457244309376833700816554385150241738305728859585 + (21160932780140289790890772719613664008684012283685738204224815930976928880652896810554544202873952 : Int) * 3) * (519522553345785585944916995293826304095950524710314705371732928130501102449663155450725214917186578755 : Int) = (173237667246935616184345004082767609024009560273622625671856983824626631603196343840673401938337481441 : Int) * 3 * 173174184448595195314972331764608768031983508236771568457244309376833700816554385150241738305728859585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082F01LogY ^ 2) * q11EdgeS001G020082F01LogH2)) = N3.frac (173237667246935616184345004082767609024009560273622625671856983824626631603196343840673401938337481441) (519522553345785585944916995293826304095950524710314705371732928130501102449663155450725214917186578755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (519522553345785585944916995293826304095950524710314705371732928130501102449663155450725214917186578755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (519522553345785585944916995293826304095950524710314705371732928130501102449663155450725214917186578755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173237667246935616184345004082767609024009560273622625671856983824626631603196343840673401938337481441 : Int) * 519522553345785585944916995293826304095950524710314705371732928130501102449663155450725214917186578755 = (173237667246935616184345004082767609024009560273622625671856983824626631603196343840673401938337481441 : Int) * 519522553345785585944916995293826304095950524710314705371732928130501102449663155450725214917186578755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082F01LogY ^ 2) * q11EdgeS001G020082F01LogH2)) = q11EdgeS001G020082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F01LogY ^ 2) 1 4 q11EdgeS001G020082F01LogH2 q11EdgeS001G020082F01LogH1 q11EdgeS001G020082F01LogH2_exact hBridge32
theorem q11EdgeS001G020082F01LogH0_exact : hsum (q11EdgeS001G020082F01LogY ^ 2) 0 6 = q11EdgeS001G020082F01LogH0 := by
  have hBridge1 : q11EdgeS001G020082F01LogY = N3.frac (-53032717911) (2145990537641) := rfl
  have hInt2 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53032717911 : Int) * (-53032717911 : Int) * (4605275387644708237844881 : Int) = (2812469169027700203921 : Int) * 2145990537641 * 2145990537641 := rfl
  have hBridge6 : (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) = N3.frac (2812469169027700203921) (4605275387644708237844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F01LogY ^ 2) = (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) := pow_two q11EdgeS001G020082F01LogY
  have hBridge8 : (q11EdgeS001G020082F01LogY ^ 2) = N3.frac (2812469169027700203921) (4605275387644708237844881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F01LogH0 = N3.frac (797677217949242538422896671092075275087106163508759950143982867568423006466413432297262284188234050613148602872025950677677772) (797514809416560443006577995690851066030735235738972340309567014713332138468945765325561446563890814849402744559548406260034385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F01LogH1 = N3.frac (173237667246935616184345004082767609024009560273622625671856983824626631603196343840673401938337481441) (519522553345785585944916995293826304095950524710314705371732928130501102449663155450725214917186578755) := rfl
  have hInt19 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (519522553345785585944916995293826304095950524710314705371732928130501102449663155450725214917186578755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (797514809416560443006577995690851066030735235738972340309567014713332138468945765325561446563890814849402744559548406260034385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2812469169027700203921 : Int) * (173237667246935616184345004082767609024009560273622625671856983824626631603196343840673401938337481441 : Int) * (797514809416560443006577995690851066030735235738972340309567014713332138468945765325561446563890814849402744559548406260034385 : Int) = (162408532682095416318675401224209056370927769787609834415852855090867997467666971700837624343235763745858312477544417643387 : Int) * 4605275387644708237844881 * 519522553345785585944916995293826304095950524710314705371732928130501102449663155450725214917186578755 := rfl
  have hBridge23 : ((q11EdgeS001G020082F01LogY ^ 2) * q11EdgeS001G020082F01LogH1) = N3.frac (162408532682095416318675401224209056370927769787609834415852855090867997467666971700837624343235763745858312477544417643387) (797514809416560443006577995690851066030735235738972340309567014713332138468945765325561446563890814849402744559548406260034385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (797514809416560443006577995690851066030735235738972340309567014713332138468945765325561446563890814849402744559548406260034385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (797514809416560443006577995690851066030735235738972340309567014713332138468945765325561446563890814849402744559548406260034385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 797514809416560443006577995690851066030735235738972340309567014713332138468945765325561446563890814849402744559548406260034385 + (162408532682095416318675401224209056370927769787609834415852855090867997467666971700837624343235763745858312477544417643387 : Int) * 1) * (797514809416560443006577995690851066030735235738972340309567014713332138468945765325561446563890814849402744559548406260034385 : Int) = (797677217949242538422896671092075275087106163508759950143982867568423006466413432297262284188234050613148602872025950677677772 : Int) * 1 * 797514809416560443006577995690851066030735235738972340309567014713332138468945765325561446563890814849402744559548406260034385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082F01LogY ^ 2) * q11EdgeS001G020082F01LogH1)) = N3.frac (797677217949242538422896671092075275087106163508759950143982867568423006466413432297262284188234050613148602872025950677677772) (797514809416560443006577995690851066030735235738972340309567014713332138468945765325561446563890814849402744559548406260034385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (797514809416560443006577995690851066030735235738972340309567014713332138468945765325561446563890814849402744559548406260034385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (797514809416560443006577995690851066030735235738972340309567014713332138468945765325561446563890814849402744559548406260034385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (797677217949242538422896671092075275087106163508759950143982867568423006466413432297262284188234050613148602872025950677677772 : Int) * 797514809416560443006577995690851066030735235738972340309567014713332138468945765325561446563890814849402744559548406260034385 = (797677217949242538422896671092075275087106163508759950143982867568423006466413432297262284188234050613148602872025950677677772 : Int) * 797514809416560443006577995690851066030735235738972340309567014713332138468945765325561446563890814849402744559548406260034385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082F01LogY ^ 2) * q11EdgeS001G020082F01LogH1)) = q11EdgeS001G020082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F01LogY ^ 2) 0 5 q11EdgeS001G020082F01LogH1 q11EdgeS001G020082F01LogH0 q11EdgeS001G020082F01LogH1_exact hBridge32
theorem q11EdgeS001G020082F01LogP0_exact : (q11EdgeS001G020082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G020082F01LogP0 := by
  have hBridge1 : q11EdgeS001G020082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G020082F01LogP1_exact : (q11EdgeS001G020082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G020082F01LogP1 := by
  have hBridge1 : q11EdgeS001G020082F01LogP1 = N3.frac (2812469169027700203921) (4605275387644708237844881) := rfl
  have hBridge2 : q11EdgeS001G020082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082F01LogY = N3.frac (-53032717911) (2145990537641) := rfl
  have hInt4 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53032717911 : Int) * (-53032717911 : Int) * (4605275387644708237844881 : Int) = (2812469169027700203921 : Int) * 2145990537641 * 2145990537641 := rfl
  have hBridge8 : (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) = N3.frac (2812469169027700203921) (4605275387644708237844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F01LogY ^ 2) = (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) := pow_two q11EdgeS001G020082F01LogY
  have hBridge10 : (q11EdgeS001G020082F01LogY ^ 2) = N3.frac (2812469169027700203921) (4605275387644708237844881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2812469169027700203921 : Int) * (4605275387644708237844881 : Int) = (2812469169027700203921 : Int) * 1 * 4605275387644708237844881 := rfl
  have hBridge15 : (q11EdgeS001G020082F01LogP0 * (q11EdgeS001G020082F01LogY ^ 2)) = N3.frac (2812469169027700203921) (4605275387644708237844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2812469169027700203921 : Int) * 4605275387644708237844881 = (2812469169027700203921 : Int) * 4605275387644708237844881 := rfl
  have hBridge19 : (q11EdgeS001G020082F01LogP0 * (q11EdgeS001G020082F01LogY ^ 2)) = q11EdgeS001G020082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F01LogY ^ 2) 0 q11EdgeS001G020082F01LogP0 q11EdgeS001G020082F01LogP1 q11EdgeS001G020082F01LogP0_exact hBridge19
theorem q11EdgeS001G020082F01LogP2_exact : (q11EdgeS001G020082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G020082F01LogP2 := by
  have hBridge1 : q11EdgeS001G020082F01LogP2 = N3.frac (7909982826731362500006418124595264983774241) (21208561396046117728501993498432945649683417904161) := rfl
  have hBridge2 : q11EdgeS001G020082F01LogP1 = N3.frac (2812469169027700203921) (4605275387644708237844881) := rfl
  have hBridge3 : q11EdgeS001G020082F01LogY = N3.frac (-53032717911) (2145990537641) := rfl
  have hInt4 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53032717911 : Int) * (-53032717911 : Int) * (4605275387644708237844881 : Int) = (2812469169027700203921 : Int) * 2145990537641 * 2145990537641 := rfl
  have hBridge8 : (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) = N3.frac (2812469169027700203921) (4605275387644708237844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F01LogY ^ 2) = (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) := pow_two q11EdgeS001G020082F01LogY
  have hBridge10 : (q11EdgeS001G020082F01LogY ^ 2) = N3.frac (2812469169027700203921) (4605275387644708237844881) := hBridge9.trans hBridge8
  have hInt11 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21208561396046117728501993498432945649683417904161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2812469169027700203921 : Int) * (2812469169027700203921 : Int) * (21208561396046117728501993498432945649683417904161 : Int) = (7909982826731362500006418124595264983774241 : Int) * 4605275387644708237844881 * 4605275387644708237844881 := rfl
  have hBridge15 : (q11EdgeS001G020082F01LogP1 * (q11EdgeS001G020082F01LogY ^ 2)) = N3.frac (7909982826731362500006418124595264983774241) (21208561396046117728501993498432945649683417904161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21208561396046117728501993498432945649683417904161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21208561396046117728501993498432945649683417904161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7909982826731362500006418124595264983774241 : Int) * 21208561396046117728501993498432945649683417904161 = (7909982826731362500006418124595264983774241 : Int) * 21208561396046117728501993498432945649683417904161 := rfl
  have hBridge19 : (q11EdgeS001G020082F01LogP1 * (q11EdgeS001G020082F01LogY ^ 2)) = q11EdgeS001G020082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F01LogY ^ 2) 1 q11EdgeS001G020082F01LogP1 q11EdgeS001G020082F01LogP2 q11EdgeS001G020082F01LogP1_exact hBridge19
theorem q11EdgeS001G020082F01LogP3_exact : (q11EdgeS001G020082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G020082F01LogP3 := by
  have hBridge1 : q11EdgeS001G020082F01LogP3 = N3.frac (22246582827720534213942880028683333516110417294517306231926998961) (97671265804562879336844440931057072542330428237541519703883049076442449841) := rfl
  have hBridge2 : q11EdgeS001G020082F01LogP2 = N3.frac (7909982826731362500006418124595264983774241) (21208561396046117728501993498432945649683417904161) := rfl
  have hBridge3 : q11EdgeS001G020082F01LogY = N3.frac (-53032717911) (2145990537641) := rfl
  have hInt4 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53032717911 : Int) * (-53032717911 : Int) * (4605275387644708237844881 : Int) = (2812469169027700203921 : Int) * 2145990537641 * 2145990537641 := rfl
  have hBridge8 : (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) = N3.frac (2812469169027700203921) (4605275387644708237844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F01LogY ^ 2) = (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) := pow_two q11EdgeS001G020082F01LogY
  have hBridge10 : (q11EdgeS001G020082F01LogY ^ 2) = N3.frac (2812469169027700203921) (4605275387644708237844881) := hBridge9.trans hBridge8
  have hInt11 : (21208561396046117728501993498432945649683417904161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97671265804562879336844440931057072542330428237541519703883049076442449841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7909982826731362500006418124595264983774241 : Int) * (2812469169027700203921 : Int) * (97671265804562879336844440931057072542330428237541519703883049076442449841 : Int) = (22246582827720534213942880028683333516110417294517306231926998961 : Int) * 21208561396046117728501993498432945649683417904161 * 4605275387644708237844881 := rfl
  have hBridge15 : (q11EdgeS001G020082F01LogP2 * (q11EdgeS001G020082F01LogY ^ 2)) = N3.frac (22246582827720534213942880028683333516110417294517306231926998961) (97671265804562879336844440931057072542330428237541519703883049076442449841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97671265804562879336844440931057072542330428237541519703883049076442449841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97671265804562879336844440931057072542330428237541519703883049076442449841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22246582827720534213942880028683333516110417294517306231926998961 : Int) * 97671265804562879336844440931057072542330428237541519703883049076442449841 = (22246582827720534213942880028683333516110417294517306231926998961 : Int) * 97671265804562879336844440931057072542330428237541519703883049076442449841 := rfl
  have hBridge19 : (q11EdgeS001G020082F01LogP2 * (q11EdgeS001G020082F01LogY ^ 2)) = q11EdgeS001G020082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F01LogY ^ 2) 2 q11EdgeS001G020082F01LogP2 q11EdgeS001G020082F01LogP3 q11EdgeS001G020082F01LogP2_exact hBridge19
theorem q11EdgeS001G020082F01LogP4_exact : (q11EdgeS001G020082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G020082F01LogP4 := by
  have hBridge1 : q11EdgeS001G020082F01LogP4 = N3.frac (62567828319185075905797275617062986396445480108084629012036782534395515401005255126081) (449803076489857650168759303284698098784372748666939138849985219160607015107933467922705813781113921) := rfl
  have hBridge2 : q11EdgeS001G020082F01LogP3 = N3.frac (22246582827720534213942880028683333516110417294517306231926998961) (97671265804562879336844440931057072542330428237541519703883049076442449841) := rfl
  have hBridge3 : q11EdgeS001G020082F01LogY = N3.frac (-53032717911) (2145990537641) := rfl
  have hInt4 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53032717911 : Int) * (-53032717911 : Int) * (4605275387644708237844881 : Int) = (2812469169027700203921 : Int) * 2145990537641 * 2145990537641 := rfl
  have hBridge8 : (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) = N3.frac (2812469169027700203921) (4605275387644708237844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F01LogY ^ 2) = (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) := pow_two q11EdgeS001G020082F01LogY
  have hBridge10 : (q11EdgeS001G020082F01LogY ^ 2) = N3.frac (2812469169027700203921) (4605275387644708237844881) := hBridge9.trans hBridge8
  have hInt11 : (97671265804562879336844440931057072542330428237541519703883049076442449841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (449803076489857650168759303284698098784372748666939138849985219160607015107933467922705813781113921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22246582827720534213942880028683333516110417294517306231926998961 : Int) * (2812469169027700203921 : Int) * (449803076489857650168759303284698098784372748666939138849985219160607015107933467922705813781113921 : Int) = (62567828319185075905797275617062986396445480108084629012036782534395515401005255126081 : Int) * 97671265804562879336844440931057072542330428237541519703883049076442449841 * 4605275387644708237844881 := rfl
  have hBridge15 : (q11EdgeS001G020082F01LogP3 * (q11EdgeS001G020082F01LogY ^ 2)) = N3.frac (62567828319185075905797275617062986396445480108084629012036782534395515401005255126081) (449803076489857650168759303284698098784372748666939138849985219160607015107933467922705813781113921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (449803076489857650168759303284698098784372748666939138849985219160607015107933467922705813781113921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (449803076489857650168759303284698098784372748666939138849985219160607015107933467922705813781113921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62567828319185075905797275617062986396445480108084629012036782534395515401005255126081 : Int) * 449803076489857650168759303284698098784372748666939138849985219160607015107933467922705813781113921 = (62567828319185075905797275617062986396445480108084629012036782534395515401005255126081 : Int) * 449803076489857650168759303284698098784372748666939138849985219160607015107933467922705813781113921 := rfl
  have hBridge19 : (q11EdgeS001G020082F01LogP3 * (q11EdgeS001G020082F01LogY ^ 2)) = q11EdgeS001G020082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F01LogY ^ 2) 3 q11EdgeS001G020082F01LogP3 q11EdgeS001G020082F01LogP4 q11EdgeS001G020082F01LogP3_exact hBridge19
theorem q11EdgeS001G020082F01LogP5_exact : (q11EdgeS001G020082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G020082F01LogP5 := by
  have hBridge1 : q11EdgeS001G020082F01LogP5 = N3.frac (175970088120726258793315131316315547891748209823673595487709074116304120756947438622157761952074074265563601) (2071467037445611540276825962833379392287623988932395689115758479774888671347911078767692068997118999608838297557268587688401) := rfl
  have hBridge2 : q11EdgeS001G020082F01LogP4 = N3.frac (62567828319185075905797275617062986396445480108084629012036782534395515401005255126081) (449803076489857650168759303284698098784372748666939138849985219160607015107933467922705813781113921) := rfl
  have hBridge3 : q11EdgeS001G020082F01LogY = N3.frac (-53032717911) (2145990537641) := rfl
  have hInt4 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53032717911 : Int) * (-53032717911 : Int) * (4605275387644708237844881 : Int) = (2812469169027700203921 : Int) * 2145990537641 * 2145990537641 := rfl
  have hBridge8 : (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) = N3.frac (2812469169027700203921) (4605275387644708237844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F01LogY ^ 2) = (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) := pow_two q11EdgeS001G020082F01LogY
  have hBridge10 : (q11EdgeS001G020082F01LogY ^ 2) = N3.frac (2812469169027700203921) (4605275387644708237844881) := hBridge9.trans hBridge8
  have hInt11 : (449803076489857650168759303284698098784372748666939138849985219160607015107933467922705813781113921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2071467037445611540276825962833379392287623988932395689115758479774888671347911078767692068997118999608838297557268587688401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62567828319185075905797275617062986396445480108084629012036782534395515401005255126081 : Int) * (2812469169027700203921 : Int) * (2071467037445611540276825962833379392287623988932395689115758479774888671347911078767692068997118999608838297557268587688401 : Int) = (175970088120726258793315131316315547891748209823673595487709074116304120756947438622157761952074074265563601 : Int) * 449803076489857650168759303284698098784372748666939138849985219160607015107933467922705813781113921 * 4605275387644708237844881 := rfl
  have hBridge15 : (q11EdgeS001G020082F01LogP4 * (q11EdgeS001G020082F01LogY ^ 2)) = N3.frac (175970088120726258793315131316315547891748209823673595487709074116304120756947438622157761952074074265563601) (2071467037445611540276825962833379392287623988932395689115758479774888671347911078767692068997118999608838297557268587688401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2071467037445611540276825962833379392287623988932395689115758479774888671347911078767692068997118999608838297557268587688401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2071467037445611540276825962833379392287623988932395689115758479774888671347911078767692068997118999608838297557268587688401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175970088120726258793315131316315547891748209823673595487709074116304120756947438622157761952074074265563601 : Int) * 2071467037445611540276825962833379392287623988932395689115758479774888671347911078767692068997118999608838297557268587688401 = (175970088120726258793315131316315547891748209823673595487709074116304120756947438622157761952074074265563601 : Int) * 2071467037445611540276825962833379392287623988932395689115758479774888671347911078767692068997118999608838297557268587688401 := rfl
  have hBridge19 : (q11EdgeS001G020082F01LogP4 * (q11EdgeS001G020082F01LogY ^ 2)) = q11EdgeS001G020082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F01LogY ^ 2) 4 q11EdgeS001G020082F01LogP4 q11EdgeS001G020082F01LogP5 q11EdgeS001G020082F01LogP4_exact hBridge19
theorem q11EdgeS001G020082F01LogP6_exact : (q11EdgeS001G020082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G020082F01LogP6 := by
  have hBridge1 : q11EdgeS001G020082F01LogP6 = N3.frac (494910447510630160069854407163518113649961623471009180673861743441994066658711340694158598671561990751219373107170979055695079521) (9539676163865574041065342114701951579549972929999636147188578701053244239452946777240142456909719249310987030666843975774387298068738555693800925281) := rfl
  have hBridge2 : q11EdgeS001G020082F01LogP5 = N3.frac (175970088120726258793315131316315547891748209823673595487709074116304120756947438622157761952074074265563601) (2071467037445611540276825962833379392287623988932395689115758479774888671347911078767692068997118999608838297557268587688401) := rfl
  have hBridge3 : q11EdgeS001G020082F01LogY = N3.frac (-53032717911) (2145990537641) := rfl
  have hInt4 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53032717911 : Int) * (-53032717911 : Int) * (4605275387644708237844881 : Int) = (2812469169027700203921 : Int) * 2145990537641 * 2145990537641 := rfl
  have hBridge8 : (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) = N3.frac (2812469169027700203921) (4605275387644708237844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F01LogY ^ 2) = (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) := pow_two q11EdgeS001G020082F01LogY
  have hBridge10 : (q11EdgeS001G020082F01LogY ^ 2) = N3.frac (2812469169027700203921) (4605275387644708237844881) := hBridge9.trans hBridge8
  have hInt11 : (2071467037445611540276825962833379392287623988932395689115758479774888671347911078767692068997118999608838297557268587688401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9539676163865574041065342114701951579549972929999636147188578701053244239452946777240142456909719249310987030666843975774387298068738555693800925281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175970088120726258793315131316315547891748209823673595487709074116304120756947438622157761952074074265563601 : Int) * (2812469169027700203921 : Int) * (9539676163865574041065342114701951579549972929999636147188578701053244239452946777240142456909719249310987030666843975774387298068738555693800925281 : Int) = (494910447510630160069854407163518113649961623471009180673861743441994066658711340694158598671561990751219373107170979055695079521 : Int) * 2071467037445611540276825962833379392287623988932395689115758479774888671347911078767692068997118999608838297557268587688401 * 4605275387644708237844881 := rfl
  have hBridge15 : (q11EdgeS001G020082F01LogP5 * (q11EdgeS001G020082F01LogY ^ 2)) = N3.frac (494910447510630160069854407163518113649961623471009180673861743441994066658711340694158598671561990751219373107170979055695079521) (9539676163865574041065342114701951579549972929999636147188578701053244239452946777240142456909719249310987030666843975774387298068738555693800925281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9539676163865574041065342114701951579549972929999636147188578701053244239452946777240142456909719249310987030666843975774387298068738555693800925281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9539676163865574041065342114701951579549972929999636147188578701053244239452946777240142456909719249310987030666843975774387298068738555693800925281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (494910447510630160069854407163518113649961623471009180673861743441994066658711340694158598671561990751219373107170979055695079521 : Int) * 9539676163865574041065342114701951579549972929999636147188578701053244239452946777240142456909719249310987030666843975774387298068738555693800925281 = (494910447510630160069854407163518113649961623471009180673861743441994066658711340694158598671561990751219373107170979055695079521 : Int) * 9539676163865574041065342114701951579549972929999636147188578701053244239452946777240142456909719249310987030666843975774387298068738555693800925281 := rfl
  have hBridge19 : (q11EdgeS001G020082F01LogP5 * (q11EdgeS001G020082F01LogY ^ 2)) = q11EdgeS001G020082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F01LogY ^ 2) 5 q11EdgeS001G020082F01LogP5 q11EdgeS001G020082F01LogP6 q11EdgeS001G020082F01LogP5_exact hBridge19
def q11EdgeS001G020082F01LogPositive : QI := ⟨((2994139185355 : Rat) / 1099511627776), ((2994139185357 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G020082F01LogPositive_exact : logPos q11EdgeS001G020082F01LogArgument q11EdgeS001G020082F01LogK = q11EdgeS001G020082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G020082F01LogArgument q11EdgeS001G020082F01LogK q11EdgeS001G020082F01LogDown q11EdgeS001G020082F01LogUp q11EdgeS001G020082F01LogY q11EdgeS001G020082F01LogH0 q11EdgeS001G020082F01LogP6 q11EdgeS001G020082F01LogPositive
    q11EdgeS001G020082F01LogDown_exact q11EdgeS001G020082F01LogUp_exact q11EdgeS001G020082F01LogY_exact q11EdgeS001G020082F01LogH0_exact q11EdgeS001G020082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F01LogDown = N3.frac (1046478909865) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G020082F01LogUp = N3.frac (523239454933) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G020082F01LogY = N3.frac (-53032717911) (2145990537641) := rfl
  have hBridge7 : q11EdgeS001G020082F01LogH0 = N3.frac (797677217949242538422896671092075275087106163508759950143982867568423006466413432297262284188234050613148602872025950677677772) (797514809416560443006577995690851066030735235738972340309567014713332138468945765325561446563890814849402744559548406260034385) := rfl
  have hBridge8 : q11EdgeS001G020082F01LogP6 = N3.frac (494910447510630160069854407163518113649961623471009180673861743441994066658711340694158598671561990751219373107170979055695079521) (9539676163865574041065342114701951579549972929999636147188578701053244239452946777240142456909719249310987030666843975774387298068738555693800925281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1046478909865 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1046478909864 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G020082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2145990537641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2145990537640 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-53032717911 : Int) * 1 < (0 : Int) * 2145990537641 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53032717910 rfl
  have hBridge16 : q11EdgeS001G020082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G020082F01LogY) = N3.frac (53032717911) (2145990537641) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-53032717911) (2145990537641))
  have hInt18 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (797514809416560443006577995690851066030735235738972340309567014713332138468945765325561446563890814849402744559548406260034385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1711459234636504194616659451472209660416155500374000130517755734280582993323577181513471824111825741815491382245086272090135879917296785785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-53032717911 : Int) * (797677217949242538422896671092075275087106163508759950143982867568423006466413432297262284188234050613148602872025950677677772 : Int) * (1711459234636504194616659451472209660416155500374000130517755734280582993323577181513471824111825741815491382245086272090135879917296785785 : Int) = (-42302990883533445456303057981526976371272227122669508413400267249773047793055832450922007414934132031412006443635916675360884567030974292 : Int) * 2145990537641 * 797514809416560443006577995690851066030735235738972340309567014713332138468945765325561446563890814849402744559548406260034385 := rfl
  have hBridge22 : (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogH0) = N3.frac (-42302990883533445456303057981526976371272227122669508413400267249773047793055832450922007414934132031412006443635916675360884567030974292) (1711459234636504194616659451472209660416155500374000130517755734280582993323577181513471824111825741815491382245086272090135879917296785785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1711459234636504194616659451472209660416155500374000130517755734280582993323577181513471824111825741815491382245086272090135879917296785785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1711459234636504194616659451472209660416155500374000130517755734280582993323577181513471824111825741815491382245086272090135879917296785785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-42302990883533445456303057981526976371272227122669508413400267249773047793055832450922007414934132031412006443635916675360884567030974292 : Int) * (1711459234636504194616659451472209660416155500374000130517755734280582993323577181513471824111825741815491382245086272090135879917296785785 : Int) = (-84605981767066890912606115963053952742544454245339016826800534499546095586111664901844014829868264062824012887271833350721769134061948584 : Int) * 1 * 1711459234636504194616659451472209660416155500374000130517755734280582993323577181513471824111825741815491382245086272090135879917296785785 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogH0)) = N3.frac (-84605981767066890912606115963053952742544454245339016826800534499546095586111664901844014829868264062824012887271833350721769134061948584) (1711459234636504194616659451472209660416155500374000130517755734280582993323577181513471824111825741815491382245086272090135879917296785785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9539676163865574041065342114701951579549972929999636147188578701053244239452946777240142456909719249310987030666843975774387298068738555693800925281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20472054779814915653236906537140840960670395588876915233439595817287893018390915398211331573271119087227251976749118658324739377099893574108005669414596459002121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53032717911 : Int) * (494910447510630160069854407163518113649961623471009180673861743441994066658711340694158598671561990751219373107170979055695079521 : Int) * (20472054779814915653236906537140840960670395588876915233439595817287893018390915398211331573271119087227251976749118658324739377099893574108005669414596459002121 : Int) = (26246446154038021452833364829942993771537253373513626565168142730973925528447168841809927888844006393259007993270858103506366310267906000631 : Int) * 2145990537641 * 9539676163865574041065342114701951579549972929999636147188578701053244239452946777240142456909719249310987030666843975774387298068738555693800925281 := rfl
  have hBridge32 : ((-q11EdgeS001G020082F01LogY) * q11EdgeS001G020082F01LogP6) = N3.frac (26246446154038021452833364829942993771537253373513626565168142730973925528447168841809927888844006393259007993270858103506366310267906000631) (20472054779814915653236906537140840960670395588876915233439595817287893018390915398211331573271119087227251976749118658324739377099893574108005669414596459002121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2145990537641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-53032717911 : Int) * (-53032717911 : Int) * (4605275387644708237844881 : Int) = (2812469169027700203921 : Int) * 2145990537641 * 2145990537641 := rfl
  have hBridge37 : (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) = N3.frac (2812469169027700203921) (4605275387644708237844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G020082F01LogY ^ 2) = (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogY) := pow_two q11EdgeS001G020082F01LogY
  have hBridge39 : (q11EdgeS001G020082F01LogY ^ 2) = N3.frac (2812469169027700203921) (4605275387644708237844881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4605275387644708237844881 - (2812469169027700203921 : Int) * 1) * (4605275387644708237844881 : Int) = (4602462918475680537640960 : Int) * 1 * 4605275387644708237844881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G020082F01LogY ^ 2)) = N3.frac (4602462918475680537640960) (4605275387644708237844881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20472054779814915653236906537140840960670395588876915233439595817287893018390915398211331573271119087227251976749118658324739377099893574108005669414596459002121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4605275387644708237844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20459552373759167827940541757313465649845839772602708384075007844287584139135800767294592913705067642271165719562351371701249352684763137914214973694476141199360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4602462918475680537640960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (26246446154038021452833364829942993771537253373513626565168142730973925528447168841809927888844006393259007993270858103506366310267906000631 : Int) * 4605275387644708237844881 * (20459552373759167827940541757313465649845839772602708384075007844287584139135800767294592913705067642271165719562351371701249352684763137914214973694476141199360 : Int) = (26246446154038021452833364829942993771537253373513626565168142730973925528447168841809927888844006393259007993270858103506366310267906000631 : Int) * 20472054779814915653236906537140840960670395588876915233439595817287893018390915398211331573271119087227251976749118658324739377099893574108005669414596459002121 * (4602462918475680537640960 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G020082F01LogY) * q11EdgeS001G020082F01LogP6) / ((1 : Rat) - (q11EdgeS001G020082F01LogY ^ 2))) = N3.frac (26246446154038021452833364829942993771537253373513626565168142730973925528447168841809927888844006393259007993270858103506366310267906000631) (20459552373759167827940541757313465649845839772602708384075007844287584139135800767294592913705067642271165719562351371701249352684763137914214973694476141199360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20459552373759167827940541757313465649845839772602708384075007844287584139135800767294592913705067642271165719562351371701249352684763137914214973694476141199360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10229776186879583913970270878656732824922919886301354192037503922143792069567900383647296456852533821135582859781175685850624676342381568957107486847238070599680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (26246446154038021452833364829942993771537253373513626565168142730973925528447168841809927888844006393259007993270858103506366310267906000631 : Int) * (10229776186879583913970270878656732824922919886301354192037503922143792069567900383647296456852533821135582859781175685850624676342381568957107486847238070599680 : Int) = (26246446154038021452833364829942993771537253373513626565168142730973925528447168841809927888844006393259007993270858103506366310267906000631 : Int) * 1 * 20459552373759167827940541757313465649845839772602708384075007844287584139135800767294592913705067642271165719562351371701249352684763137914214973694476141199360 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G020082F01LogY) * q11EdgeS001G020082F01LogP6) / ((1 : Rat) - (q11EdgeS001G020082F01LogY ^ 2)))) = N3.frac (26246446154038021452833364829942993771537253373513626565168142730973925528447168841809927888844006393259007993270858103506366310267906000631) (10229776186879583913970270878656732824922919886301354192037503922143792069567900383647296456852533821135582859781175685850624676342381568957107486847238070599680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G020082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G020082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G020082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G020082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((523239454933 : Int) * 1099511627776 - (1046478909865 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G020082F01LogUp - q11EdgeS001G020082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1046478909865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1046478909865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1046478909865 : Int) = (1 : Int) * 1099511627776 * (1046478909865 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G020082F01LogUp - q11EdgeS001G020082F01LogDown) / q11EdgeS001G020082F01LogDown) = N3.frac (1) (1046478909865) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1711459234636504194616659451472209660416155500374000130517755734280582993323577181513471824111825741815491382245086272090135879917296785785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10229776186879583913970270878656732824922919886301354192037503922143792069567900383647296456852533821135582859781175685850624676342381568957107486847238070599680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (787692766389727961375710857656568427519064831245204272786887802005071989356728329540841827177645104227439880203150527810498100078363380809697276487237331436175360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-84605981767066890912606115963053952742544454245339016826800534499546095586111664901844014829868264062824012887271833350721769134061948584 : Int) * 10229776186879583913970270878656732824922919886301354192037503922143792069567900383647296456852533821135582859781175685850624676342381568957107486847238070599680 - (26246446154038021452833364829942993771537253373513626565168142730973925528447168841809927888844006393259007993270858103506366310267906000631 : Int) * 1711459234636504194616659451472209660416155500374000130517755734280582993323577181513471824111825741815491382245086272090135879917296785785) * (787692766389727961375710857656568427519064831245204272786887802005071989356728329540841827177645104227439880203150527810498100078363380809697276487237331436175360 : Int) = (-38939589376415489796563022865622104375970073503800183477966726037866309568987906701831310266096243018236682538204690282580213258316724459614174800877814379288651 : Int) * 1711459234636504194616659451472209660416155500374000130517755734280582993323577181513471824111825741815491382245086272090135879917296785785 * 10229776186879583913970270878656732824922919886301354192037503922143792069567900383647296456852533821135582859781175685850624676342381568957107486847238070599680 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082F01LogY) * q11EdgeS001G020082F01LogP6) / ((1 : Rat) - (q11EdgeS001G020082F01LogY ^ 2))))) = N3.frac (-38939589376415489796563022865622104375970073503800183477966726037866309568987906701831310266096243018236682538204690282580213258316724459614174800877814379288651) (787692766389727961375710857656568427519064831245204272786887802005071989356728329540841827177645104227439880203150527810498100078363380809697276487237331436175360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G020082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (787692766389727961375710857656568427519064831245204272786887802005071989356728329540841827177645104227439880203150527810498100078363380809697276487237331436175360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (75120236052487178933688245549828379394442065357704570082367687416560362754509766534885580747379789755577075977625897198724565513454759674997069977496846336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-38939589376415489796563022865622104375970073503800183477966726037866309568987906701831310266096243018236682538204690282580213258316724459614174800877814379288651 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 787692766389727961375710857656568427519064831245204272786887802005071989356728329540841827177645104227439880203150527810498100078363380809697276487237331436175360) * (75120236052487178933688245549828379394442065357704570082367687416560362754509766534885580747379789755577075977625897198724565513454759674997069977496846336000000000000000000000 : Int) = (204563950663146863840946604578630572928129317210554153036029485835941994064923228094329969422631920142798991645755569976361013131398161887311575075163860381178453224955517937573 : Int) * 787692766389727961375710857656568427519064831245204272786887802005071989356728329540841827177645104227439880203150527810498100078363380809697276487237331436175360 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082F01LogY) * q11EdgeS001G020082F01LogP6) / ((1 : Rat) - (q11EdgeS001G020082F01LogY ^ 2))))) + ((q11EdgeS001G020082F01LogK : Rat) * L2.lo)) = N3.frac (204563950663146863840946604578630572928129317210554153036029485835941994064923228094329969422631920142798991645755569976361013131398161887311575075163860381178453224955517937573) (75120236052487178933688245549828379394442065357704570082367687416560362754509766534885580747379789755577075977625897198724565513454759674997069977496846336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1711459234636504194616659451472209660416155500374000130517755734280582993323577181513471824111825741815491382245086272090135879917296785785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10229776186879583913970270878656732824922919886301354192037503922143792069567900383647296456852533821135582859781175685850624676342381568957107486847238070599680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (787692766389727961375710857656568427519064831245204272786887802005071989356728329540841827177645104227439880203150527810498100078363380809697276487237331436175360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-84605981767066890912606115963053952742544454245339016826800534499546095586111664901844014829868264062824012887271833350721769134061948584 : Int) * 10229776186879583913970270878656732824922919886301354192037503922143792069567900383647296456852533821135582859781175685850624676342381568957107486847238070599680 + (26246446154038021452833364829942993771537253373513626565168142730973925528447168841809927888844006393259007993270858103506366310267906000631 : Int) * 1711459234636504194616659451472209660416155500374000130517755734280582993323577181513471824111825741815491382245086272090135879917296785785) * (787692766389727961375710857656568427519064831245204272786887802005071989356728329540841827177645104227439880203150527810498100078363380809697276487237331436175360 : Int) = (-38939589376415489792521070157900249072233735319988962437149989018345211077952012721261325734715379016597953643322713298018326027353012311674194389096556855191477 : Int) * 1711459234636504194616659451472209660416155500374000130517755734280582993323577181513471824111825741815491382245086272090135879917296785785 * 10229776186879583913970270878656732824922919886301354192037503922143792069567900383647296456852533821135582859781175685850624676342381568957107486847238070599680 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082F01LogY) * q11EdgeS001G020082F01LogP6) / ((1 : Rat) - (q11EdgeS001G020082F01LogY ^ 2))))) = N3.frac (-38939589376415489792521070157900249072233735319988962437149989018345211077952012721261325734715379016597953643322713298018326027353012311674194389096556855191477) (787692766389727961375710857656568427519064831245204272786887802005071989356728329540841827177645104227439880203150527810498100078363380809697276487237331436175360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (787692766389727961375710857656568427519064831245204272786887802005071989356728329540841827177645104227439880203150527810498100078363380809697276487237331436175360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1046478909865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (787692766389727961375710857656568427519064831245204272786887802005071989356728329540841827177645104227439880203150527810498100078363380809697276487237331436175360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-38939589376415489792521070157900249072233735319988962437149989018345211077952012721261325734715379016597953643322713298018326027353012311674194389096556855191477 : Int) * 1046478909865 + (1 : Int) * 787692766389727961375710857656568427519064831245204272786887802005071989356728329540841827177645104227439880203150527810498100078363380809697276487237331436175360) * (787692766389727961375710857656568427519064831245204272786887802005071989356728329540841827177645104227439880203150527810498100078363380809697276487237331436175360 : Int) = (-38939589375662782060942090219222963020307469510648274706036327954227605453524331948741538179865359968357031448588789442360088014391661536025838766218093604005813 : Int) * 787692766389727961375710857656568427519064831245204272786887802005071989356728329540841827177645104227439880203150527810498100078363380809697276487237331436175360 * 1046478909865 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082F01LogY) * q11EdgeS001G020082F01LogP6) / ((1 : Rat) - (q11EdgeS001G020082F01LogY ^ 2))))) + ((q11EdgeS001G020082F01LogUp - q11EdgeS001G020082F01LogDown) / q11EdgeS001G020082F01LogDown)) = N3.frac (-38939589375662782060942090219222963020307469510648274706036327954227605453524331948741538179865359968357031448588789442360088014391661536025838766218093604005813) (787692766389727961375710857656568427519064831245204272786887802005071989356728329540841827177645104227439880203150527810498100078363380809697276487237331436175360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G020082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (787692766389727961375710857656568427519064831245204272786887802005071989356728329540841827177645104227439880203150527810498100078363380809697276487237331436175360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (75120236052487178933688245549828379394442065357704570082367687416560362754509766534885580747379789755577075977625897198724565513454759674997069977496846336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-38939589375662782060942090219222963020307469510648274706036327954227605453524331948741538179865359968357031448588789442360088014391661536025838766218093604005813 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 787692766389727961375710857656568427519064831245204272786887802005071989356728329540841827177645104227439880203150527810498100078363380809697276487237331436175360) * (75120236052487178933688245549828379394442065357704570082367687416560362754509766534885580747379789755577075977625897198724565513454759674997069977496846336000000000000000000000 : Int) = (204563950663218647644769284452283799132158919969322061369045562630434669961244632166243694326087444241008660606167259854551042730086064818031935681831681721598377684980251416667 : Int) * 787692766389727961375710857656568427519064831245204272786887802005071989356728329540841827177645104227439880203150527810498100078363380809697276487237331436175360 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082F01LogY) * q11EdgeS001G020082F01LogP6) / ((1 : Rat) - (q11EdgeS001G020082F01LogY ^ 2))))) + ((q11EdgeS001G020082F01LogUp - q11EdgeS001G020082F01LogDown) / q11EdgeS001G020082F01LogDown)) + ((q11EdgeS001G020082F01LogK : Rat) * L2.hi)) = N3.frac (204563950663218647644769284452283799132158919969322061369045562630434669961244632166243694326087444241008660606167259854551042730086064818031935681831681721598377684980251416667) (75120236052487178933688245549828379394442065357704570082367687416560362754509766534885580747379789755577075977625897198724565513454759674997069977496846336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (75120236052487178933688245549828379394442065357704570082367687416560362754509766534885580747379789755577075977625897198724565513454759674997069977496846336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2994139185355 : Int) * 75120236052487178933688245549828379394442065357704570082367687416560362754509766534885580747379789755577075977625897198724565513454759674997069977496846336000000000000000000000 ≤ (204563950663146863840946604578630572928129317210554153036029485835941994064923228094329969422631920142798991645755569976361013131398161887311575075163860381178453224955517937573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56699962213195664847967885032310439942620392460899496413588906667913321315725228842533660750640833634387860587224257646342526549282526945510007084860329228718232734055580827648 rfl
  have hInt115 : (204563950663146863840946604578630572928129317210554153036029485835941994064923228094329969422631920142798991645755569976361013131398161887311575075163860381178453224955517937573 : Int) * 1099511627776 < ((2994139185355 : Int)+1) * 75120236052487178933688245549828379394442065357704570082367687416560362754509766534885580747379789755577075977625897198724565513454759674997069977496846336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18420273839291514085720360517517939451821672896805073668778780748647041438784537692351919996738956121189215390401639552382038964172232729487062892636517107281767265944419172351 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082F01LogY) * q11EdgeS001G020082F01LogP6) / ((1 : Rat) - (q11EdgeS001G020082F01LogY ^ 2))))) + ((q11EdgeS001G020082F01LogK : Rat) * L2.lo))) = N3.frac (2994139185355) 1099511627776 := root129_rdn_cert (2994139185355 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (75120236052487178933688245549828379394442065357704570082367687416560362754509766534885580747379789755577075977625897198724565513454759674997069977496846336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2994139185357 : Int)-1) * 75120236052487178933688245549828379394442065357704570082367687416560362754509766534885580747379789755577075977625897198724565513454759674997069977496846336000000000000000000000 < (204563950663218647644769284452283799132158919969322061369045562630434669961244632166243694326087444241008660606167259854551042730086064818031935681831681721598377684980251416667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60506853149736285061292398829008080331741474528456206221283526125699760140909694341499828444968649883169625677220965154574146192052414173556058432024849317470781553263186542591 rfl
  have hInt119 : (204563950663218647644769284452283799132158919969322061369045562630434669961244632166243694326087444241008660606167259854551042730086064818031935681831681721598377684980251416667 : Int) * 1099511627776 ≤ (2994139185357 : Int) * 75120236052487178933688245549828379394442065357704570082367687416560362754509766534885580747379789755577075977625897198724565513454759674997069977496846336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14613382902750893872395846720820299062700590829248363861084161290860602613600072193385752302411139872407450300404932044150419321402345501441011545471997018529218446736813457408 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082F01LogY) * q11EdgeS001G020082F01LogP6) / ((1 : Rat) - (q11EdgeS001G020082F01LogY ^ 2))))) + ((q11EdgeS001G020082F01LogUp - q11EdgeS001G020082F01LogDown) / q11EdgeS001G020082F01LogDown)) + ((q11EdgeS001G020082F01LogK : Rat) * L2.hi))) = N3.frac (2994139185357) 1099511627776 := root129_rup_cert (2994139185357 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G020082F01LogPositive.lo = N3.frac (2994139185355) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G020082F01LogPositive.hi = N3.frac (2994139185357) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2994139185355 : Int) * 1099511627776 = (2994139185355 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082F01LogY) * q11EdgeS001G020082F01LogP6) / ((1 : Rat) - (q11EdgeS001G020082F01LogY ^ 2))))) + ((q11EdgeS001G020082F01LogK : Rat) * L2.lo))) = q11EdgeS001G020082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2994139185357 : Int) * 1099511627776 = (2994139185357 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G020082F01LogY * q11EdgeS001G020082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082F01LogY) * q11EdgeS001G020082F01LogP6) / ((1 : Rat) - (q11EdgeS001G020082F01LogY ^ 2))))) + ((q11EdgeS001G020082F01LogUp - q11EdgeS001G020082F01LogDown) / q11EdgeS001G020082F01LogDown)) + ((q11EdgeS001G020082F01LogK : Rat) * L2.hi))) = q11EdgeS001G020082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G020082F01LogValue : QI := ⟨((2994139185355 : Rat) / 1099511627776), ((2994139185357 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G020082F01LogValue_exact : logI q11EdgeS001G020082F01LogArgument = q11EdgeS001G020082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G020082F01LogArgument q11EdgeS001G020082F01LogK q11EdgeS001G020082F01LogPositive q11EdgeS001G020082F01LogValue q11EdgeS001G020082F01LogK_exact q11EdgeS001G020082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F01LogArgument = N3.frac (382350435477255146250983179540398710517709081) (25107932523135541619802086076706002025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25107932523135541619802086076706002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25107932523135541619802086076706002024999999 rfl
  have hInt7 : (0 : Int) * 25107932523135541619802086076706002025000000 < (382350435477255146250983179540398710517709081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382350435477255146250983179540398710517709080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G020082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082F01LogPositive.lo = N3.frac (2994139185355) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G020082F01LogPositive.hi = N3.frac (2994139185357) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G020082F01LogValue.lo = N3.frac (2994139185355) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G020082F01LogValue.hi = N3.frac (2994139185357) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2994139185355 : Int) * 1099511627776 = (2994139185355 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G020082F01LogPositive.lo = q11EdgeS001G020082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2994139185357 : Int) * 1099511627776 = (2994139185357 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G020082F01LogPositive.hi = q11EdgeS001G020082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G020082F01AtanMagnitude : Rat := ((19546553041424997380741 : Rat) / 531695096850000000000)
def q11EdgeS001G020082F01AtanReduced : Rat := ((531695096850000000000 : Rat) / 19546553041424997380741)
def q11EdgeS001G020082F01AtanRatio : Rat := ((531695096850000000000 : Rat) / 19546553041424997380741)
def q11EdgeS001G020082F01AtanDown : Rat := ((14954169673 : Rat) / 549755813888)
def q11EdgeS001G020082F01AtanUp : Rat := ((29908339347 : Rat) / 1099511627776)
def q11EdgeS001G020082F01AtanIndex : Nat := 0
theorem q11EdgeS001G020082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G020082F01AtanArgument = q11EdgeS001G020082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G020082F01AtanArgument = N3.frac (19546553041424997380741) (531695096850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt5 : (0 : Int) * 531695096850000000000 ≤ (19546553041424997380741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19546553041424997380741 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G020082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G020082F01AtanMagnitude = N3.frac (19546553041424997380741) (531695096850000000000) := rfl
  have hInt8 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19546553041424997380741 : Int) * 531695096850000000000 = (19546553041424997380741 : Int) * 531695096850000000000 := rfl
  have hBridge11 : q11EdgeS001G020082F01AtanArgument = q11EdgeS001G020082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G020082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G020082F01AtanMagnitude = q11EdgeS001G020082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G020082F01AtanMagnitude = N3.frac (19546553041424997380741) (531695096850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt5 : (1 : Int) * 531695096850000000000 < (19546553041424997380741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19014857944574997380740 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G020082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19546553041424997380741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19546553041424997380741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 531695096850000000000 * (19546553041424997380741 : Int) = (531695096850000000000 : Int) * 1 * (19546553041424997380741 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G020082F01AtanMagnitude) = N3.frac (531695096850000000000) (19546553041424997380741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G020082F01AtanReduced = N3.frac (531695096850000000000) (19546553041424997380741) := rfl
  have hInt14 : (19546553041424997380741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19546553041424997380741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (531695096850000000000 : Int) * 19546553041424997380741 = (531695096850000000000 : Int) * 19546553041424997380741 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G020082F01AtanMagnitude) = q11EdgeS001G020082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G020082F01AtanIndex_exact : atIdx q11EdgeS001G020082F01AtanReduced = q11EdgeS001G020082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G020082F01AtanReduced = N3.frac (531695096850000000000) (19546553041424997380741) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19546553041424997380741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19546553041424997380740 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (531695096850000000000 : Int) * 8 < (1 : Int) * 19546553041424997380741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15292992266624997380740 rfl
  have hBridge13 : q11EdgeS001G020082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G020082F01AtanIndex]
theorem q11EdgeS001G020082F01AtanRatio_exact : (q11EdgeS001G020082F01AtanReduced - (q11EdgeS001G020082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G020082F01AtanReduced * ((q11EdgeS001G020082F01AtanIndex : Rat) / 4)) = q11EdgeS001G020082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G020082F01AtanReduced = N3.frac (531695096850000000000) (19546553041424997380741) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G020082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G020082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G020082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G020082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19546553041424997380741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19546553041424997380741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((531695096850000000000 : Int) * 1 - (0 : Int) * 19546553041424997380741) * (19546553041424997380741 : Int) = (531695096850000000000 : Int) * 19546553041424997380741 * 1 := rfl
  have hBridge16 : (q11EdgeS001G020082F01AtanReduced - ((q11EdgeS001G020082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (531695096850000000000) (19546553041424997380741) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19546553041424997380741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (531695096850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19546553041424997380741 * 1 := rfl
  have hBridge22 : (q11EdgeS001G020082F01AtanReduced * ((q11EdgeS001G020082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G020082F01AtanReduced * ((q11EdgeS001G020082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19546553041424997380741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19546553041424997380741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (531695096850000000000 : Int) * 1 * (19546553041424997380741 : Int) = (531695096850000000000 : Int) * 19546553041424997380741 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082F01AtanReduced - ((q11EdgeS001G020082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082F01AtanReduced * ((q11EdgeS001G020082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (531695096850000000000) (19546553041424997380741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G020082F01AtanRatio = N3.frac (531695096850000000000) (19546553041424997380741) := rfl
  have hInt35 : (19546553041424997380741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19546553041424997380741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (531695096850000000000 : Int) * 19546553041424997380741 = (531695096850000000000 : Int) * 19546553041424997380741 := rfl
  have hBridge38 : ((q11EdgeS001G020082F01AtanReduced - ((q11EdgeS001G020082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082F01AtanReduced * ((q11EdgeS001G020082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G020082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G020082F01AtanDown_exact : rdn q11EdgeS001G020082F01AtanRatio = q11EdgeS001G020082F01AtanDown := by
  have hBridge1 : q11EdgeS001G020082F01AtanRatio = N3.frac (531695096850000000000) (19546553041424997380741) := rfl
  have hInt2 : 0 < (19546553041424997380741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29908339346 : Int) * 19546553041424997380741 ≤ (531695096850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10534253035237007064614 rfl
  have hInt4 : (531695096850000000000 : Int) * 1099511627776 < ((29908339346 : Int)+1) * 19546553041424997380741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9012300006187990316126 rfl
  have hBridge5 : (rdn q11EdgeS001G020082F01AtanRatio) = N3.frac (29908339346) 1099511627776 := root129_rdn_cert (29908339346 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082F01AtanDown = N3.frac (14954169673) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29908339346 : Int) * 549755813888 = (14954169673 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G020082F01AtanRatio) = q11EdgeS001G020082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G020082F01AtanUp_exact : rup q11EdgeS001G020082F01AtanRatio = q11EdgeS001G020082F01AtanUp := by
  have hBridge1 : q11EdgeS001G020082F01AtanRatio = N3.frac (531695096850000000000) (19546553041424997380741) := rfl
  have hInt2 : 0 < (19546553041424997380741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29908339347 : Int)-1) * 19546553041424997380741 < (531695096850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10534253035237007064613 rfl
  have hInt4 : (531695096850000000000 : Int) * 1099511627776 ≤ (29908339347 : Int) * 19546553041424997380741 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9012300006187990316127 rfl
  have hBridge5 : (rup q11EdgeS001G020082F01AtanRatio) = N3.frac (29908339347) 1099511627776 := root129_rup_cert (29908339347 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082F01AtanUp = N3.frac (29908339347) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29908339347 : Int) * 1099511627776 = (29908339347 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G020082F01AtanRatio) = q11EdgeS001G020082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G020082F01AtanH0 : Rat := ((8735634761219371616627054596967897825367262994947271551710253886636054697701066232186456101924301594418155031870565998357 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G020082F01AtanH1 : Rat := ((9632696664493281320648423537367543919204786329478661460549316616386361040378384538128222295251707 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G020082F01AtanH2 : Rat := ((19121535339104471007948332232298368909884547226341347628690087625568053237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G020082F01AtanH3 : Rat := ((9037840319379167961574267555732833617937764475295 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G020082F01AtanH4 : Rat := ((3322533359224750374099623 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G020082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082F01AtanP1 : Rat := ((223627190608872926929 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G020082F01AtanP2 : Rat := ((50009120379617183803141440167087373371041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G020082F01AtanP3 : Rat := ((11183399095314723588292251731881780210953542042094387197663089 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G020082F01AtanP4 : Rat := ((2500912121143042741855919555205456789416076689470783732995236418113661068257423681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G020082F01AtanP5 : Rat := ((559271951610895919603712934315409291666253244215055756033439731108793555218004702051260800283307205649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G020082F01AtanP6 : Rat := ((125068415325086178010064492164705317687733009115630934635246508407224487323442095422108992341742927969258167033582753021921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G020082F01AtanH6_exact : hsum (-q11EdgeS001G020082F01AtanDown ^ 2) 6 0 = q11EdgeS001G020082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G020082F01AtanDown = N3.frac (14954169673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14954169673 : Int) * (14954169673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223627190608872926929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F01AtanDown ^ 2) = (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) := pow_two q11EdgeS001G020082F01AtanDown
  have hBridge8 : (q11EdgeS001G020082F01AtanDown ^ 2) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F01AtanDown ^ 2)) = N3.frac (-223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G020082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G020082F01AtanH5_exact : hsum (-q11EdgeS001G020082F01AtanDown ^ 2) 5 1 = q11EdgeS001G020082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G020082F01AtanDown = N3.frac (14954169673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14954169673 : Int) * (14954169673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223627190608872926929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F01AtanDown ^ 2) = (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) := pow_two q11EdgeS001G020082F01AtanDown
  have hBridge8 : (q11EdgeS001G020082F01AtanDown ^ 2) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F01AtanDown ^ 2)) = N3.frac (-223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-223627190608872926929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F01AtanDown ^ 2)) * q11EdgeS001G020082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082F01AtanDown ^ 2)) * q11EdgeS001G020082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082F01AtanDown ^ 2)) * q11EdgeS001G020082F01AtanH6)) = q11EdgeS001G020082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F01AtanDown ^ 2) 5 0 q11EdgeS001G020082F01AtanH6 q11EdgeS001G020082F01AtanH5 q11EdgeS001G020082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_adb9573fc9e5d375 : q11EdgeS001G020082F01AtanH4 = N3.frac (3322533359224750374099623) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G020082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F01AtanH4_exact : hsum (-q11EdgeS001G020082F01AtanDown ^ 2) 4 2 = q11EdgeS001G020082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G020082F01AtanDown = N3.frac (14954169673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14954169673 : Int) * (14954169673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223627190608872926929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F01AtanDown ^ 2) = (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) := pow_two q11EdgeS001G020082F01AtanDown
  have hBridge8 : (q11EdgeS001G020082F01AtanDown ^ 2) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F01AtanDown ^ 2)) = N3.frac (-223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F01AtanH4 = N3.frac (3322533359224750374099623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_adb9573fc9e5d375
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-223627190608872926929 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-223627190608872926929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F01AtanDown ^ 2)) * q11EdgeS001G020082F01AtanH5) = N3.frac (-223627190608872926929) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-223627190608872926929 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322533359224750374099623 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082F01AtanDown ^ 2)) * q11EdgeS001G020082F01AtanH5)) = N3.frac (3322533359224750374099623) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322533359224750374099623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322533359224750374099623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082F01AtanDown ^ 2)) * q11EdgeS001G020082F01AtanH5)) = q11EdgeS001G020082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F01AtanDown ^ 2) 4 1 q11EdgeS001G020082F01AtanH5 q11EdgeS001G020082F01AtanH4 q11EdgeS001G020082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6eaaba5d03e0cb3a : q11EdgeS001G020082F01AtanH3 = N3.frac (9037840319379167961574267555732833617937764475295) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G020082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F01AtanH3_exact : hsum (-q11EdgeS001G020082F01AtanDown ^ 2) 3 3 = q11EdgeS001G020082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G020082F01AtanDown = N3.frac (14954169673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14954169673 : Int) * (14954169673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223627190608872926929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F01AtanDown ^ 2) = (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) := pow_two q11EdgeS001G020082F01AtanDown
  have hBridge8 : (q11EdgeS001G020082F01AtanDown ^ 2) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F01AtanDown ^ 2)) = N3.frac (-223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F01AtanH3 = N3.frac (9037840319379167961574267555732833617937764475295) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6eaaba5d03e0cb3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F01AtanH4 = N3.frac (3322533359224750374099623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_adb9573fc9e5d375
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-223627190608872926929 : Int) * (3322533359224750374099623 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-743008800827692115861763814166795169045447767 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F01AtanDown ^ 2)) * q11EdgeS001G020082F01AtanH4) = N3.frac (-743008800827692115861763814166795169045447767) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-743008800827692115861763814166795169045447767 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9037840319379167961574267555732833617937764475295 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082F01AtanDown ^ 2)) * q11EdgeS001G020082F01AtanH4)) = N3.frac (9037840319379167961574267555732833617937764475295) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9037840319379167961574267555732833617937764475295 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9037840319379167961574267555732833617937764475295 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082F01AtanDown ^ 2)) * q11EdgeS001G020082F01AtanH4)) = q11EdgeS001G020082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F01AtanDown ^ 2) 3 2 q11EdgeS001G020082F01AtanH4 q11EdgeS001G020082F01AtanH3 q11EdgeS001G020082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_576102ff09553b5d : q11EdgeS001G020082F01AtanH2 = N3.frac (19121535339104471007948332232298368909884547226341347628690087625568053237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G020082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F01AtanH2_exact : hsum (-q11EdgeS001G020082F01AtanDown ^ 2) 2 4 = q11EdgeS001G020082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G020082F01AtanDown = N3.frac (14954169673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14954169673 : Int) * (14954169673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223627190608872926929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F01AtanDown ^ 2) = (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) := pow_two q11EdgeS001G020082F01AtanDown
  have hBridge8 : (q11EdgeS001G020082F01AtanDown ^ 2) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F01AtanDown ^ 2)) = N3.frac (-223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F01AtanH2 = N3.frac (19121535339104471007948332232298368909884547226341347628690087625568053237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_576102ff09553b5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F01AtanH3 = N3.frac (9037840319379167961574267555732833617937764475295) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6eaaba5d03e0cb3a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-223627190608872926929 : Int) * (9037840319379167961574267555732833617937764475295 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2021106839794362164162203586709128861985368902992780444085904560719055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F01AtanDown ^ 2)) * q11EdgeS001G020082F01AtanH3) = N3.frac (-2021106839794362164162203586709128861985368902992780444085904560719055) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2021106839794362164162203586709128861985368902992780444085904560719055 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19121535339104471007948332232298368909884547226341347628690087625568053237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082F01AtanDown ^ 2)) * q11EdgeS001G020082F01AtanH3)) = N3.frac (19121535339104471007948332232298368909884547226341347628690087625568053237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19121535339104471007948332232298368909884547226341347628690087625568053237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19121535339104471007948332232298368909884547226341347628690087625568053237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082F01AtanDown ^ 2)) * q11EdgeS001G020082F01AtanH3)) = q11EdgeS001G020082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F01AtanDown ^ 2) 2 3 q11EdgeS001G020082F01AtanH3 q11EdgeS001G020082F01AtanH2 q11EdgeS001G020082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1fdec8095b9255fa : q11EdgeS001G020082F01AtanH1 = N3.frac (9632696664493281320648423537367543919204786329478661460549316616386361040378384538128222295251707) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G020082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F01AtanH1_exact : hsum (-q11EdgeS001G020082F01AtanDown ^ 2) 1 5 = q11EdgeS001G020082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G020082F01AtanDown = N3.frac (14954169673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14954169673 : Int) * (14954169673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223627190608872926929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F01AtanDown ^ 2) = (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) := pow_two q11EdgeS001G020082F01AtanDown
  have hBridge8 : (q11EdgeS001G020082F01AtanDown ^ 2) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F01AtanDown ^ 2)) = N3.frac (-223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F01AtanH1 = N3.frac (9632696664493281320648423537367543919204786329478661460549316616386361040378384538128222295251707) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1fdec8095b9255fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F01AtanH2 = N3.frac (19121535339104471007948332232298368909884547226341347628690087625568053237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_576102ff09553b5d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-223627190608872926929 : Int) * (19121535339104471007948332232298368909884547226341347628690087625568053237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-4276095228012215157240801014615035350384464747643028860187512655294363045989818420688682919173 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F01AtanDown ^ 2)) * q11EdgeS001G020082F01AtanH2) = N3.frac (-4276095228012215157240801014615035350384464747643028860187512655294363045989818420688682919173) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-4276095228012215157240801014615035350384464747643028860187512655294363045989818420688682919173 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9632696664493281320648423537367543919204786329478661460549316616386361040378384538128222295251707 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082F01AtanDown ^ 2)) * q11EdgeS001G020082F01AtanH2)) = N3.frac (9632696664493281320648423537367543919204786329478661460549316616386361040378384538128222295251707) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9632696664493281320648423537367543919204786329478661460549316616386361040378384538128222295251707 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9632696664493281320648423537367543919204786329478661460549316616386361040378384538128222295251707 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082F01AtanDown ^ 2)) * q11EdgeS001G020082F01AtanH2)) = q11EdgeS001G020082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F01AtanDown ^ 2) 1 4 q11EdgeS001G020082F01AtanH2 q11EdgeS001G020082F01AtanH1 q11EdgeS001G020082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8dafc6c0a0918d95 : q11EdgeS001G020082F01AtanH0 = N3.frac (8735634761219371616627054596967897825367262994947271551710253886636054697701066232186456101924301594418155031870565998357) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G020082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F01AtanH0_exact : hsum (-q11EdgeS001G020082F01AtanDown ^ 2) 0 6 = q11EdgeS001G020082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G020082F01AtanDown = N3.frac (14954169673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14954169673 : Int) * (14954169673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223627190608872926929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F01AtanDown ^ 2) = (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) := pow_two q11EdgeS001G020082F01AtanDown
  have hBridge8 : (q11EdgeS001G020082F01AtanDown ^ 2) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F01AtanDown ^ 2)) = N3.frac (-223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F01AtanH0 = N3.frac (8735634761219371616627054596967897825367262994947271551710253886636054697701066232186456101924301594418155031870565998357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8dafc6c0a0918d95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F01AtanH1 = N3.frac (9632696664493281320648423537367543919204786329478661460549316616386361040378384538128222295251707) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1fdec8095b9255fa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-223627190608872926929 : Int) * (9632696664493281320648423537367543919204786329478661460549316616386361040378384538128222295251707 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2154132893068093487945335639949972047219985671145901373959658689476562346155193000771582758977298087122791259873517803 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F01AtanDown ^ 2)) * q11EdgeS001G020082F01AtanH1) = N3.frac (-2154132893068093487945335639949972047219985671145901373959658689476562346155193000771582758977298087122791259873517803) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2154132893068093487945335639949972047219985671145901373959658689476562346155193000771582758977298087122791259873517803 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735634761219371616627054596967897825367262994947271551710253886636054697701066232186456101924301594418155031870565998357 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082F01AtanDown ^ 2)) * q11EdgeS001G020082F01AtanH1)) = N3.frac (8735634761219371616627054596967897825367262994947271551710253886636054697701066232186456101924301594418155031870565998357) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735634761219371616627054596967897825367262994947271551710253886636054697701066232186456101924301594418155031870565998357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735634761219371616627054596967897825367262994947271551710253886636054697701066232186456101924301594418155031870565998357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082F01AtanDown ^ 2)) * q11EdgeS001G020082F01AtanH1)) = q11EdgeS001G020082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F01AtanDown ^ 2) 0 5 q11EdgeS001G020082F01AtanH1 q11EdgeS001G020082F01AtanH0 q11EdgeS001G020082F01AtanH1_exact hBridge33
theorem q11EdgeS001G020082F01AtanP0_exact : (q11EdgeS001G020082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G020082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G020082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_74e43b74cc026322 : q11EdgeS001G020082F01AtanP1 = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G020082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F01AtanP1_exact : (q11EdgeS001G020082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G020082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G020082F01AtanP1 = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_74e43b74cc026322
  have hBridge2 : q11EdgeS001G020082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082F01AtanDown = N3.frac (14954169673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14954169673 : Int) * (14954169673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223627190608872926929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F01AtanDown ^ 2) = (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) := pow_two q11EdgeS001G020082F01AtanDown
  have hBridge10 : (q11EdgeS001G020082F01AtanDown ^ 2) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (223627190608872926929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223627190608872926929 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F01AtanP0 * (q11EdgeS001G020082F01AtanDown ^ 2)) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (223627190608872926929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (223627190608872926929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F01AtanP0 * (q11EdgeS001G020082F01AtanDown ^ 2)) = q11EdgeS001G020082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F01AtanDown ^ 2) 0 q11EdgeS001G020082F01AtanP0 q11EdgeS001G020082F01AtanP1 q11EdgeS001G020082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4200a5fc4b8e68cf : q11EdgeS001G020082F01AtanP2 = N3.frac (50009120379617183803141440167087373371041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G020082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F01AtanP2_exact : (q11EdgeS001G020082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G020082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G020082F01AtanP2 = N3.frac (50009120379617183803141440167087373371041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4200a5fc4b8e68cf
  have hBridge2 : q11EdgeS001G020082F01AtanP1 = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_74e43b74cc026322
  have hBridge3 : q11EdgeS001G020082F01AtanDown = N3.frac (14954169673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14954169673 : Int) * (14954169673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223627190608872926929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F01AtanDown ^ 2) = (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) := pow_two q11EdgeS001G020082F01AtanDown
  have hBridge10 : (q11EdgeS001G020082F01AtanDown ^ 2) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (223627190608872926929 : Int) * (223627190608872926929 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (50009120379617183803141440167087373371041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F01AtanP1 * (q11EdgeS001G020082F01AtanDown ^ 2)) = N3.frac (50009120379617183803141440167087373371041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50009120379617183803141440167087373371041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (50009120379617183803141440167087373371041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F01AtanP1 * (q11EdgeS001G020082F01AtanDown ^ 2)) = q11EdgeS001G020082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F01AtanDown ^ 2) 1 q11EdgeS001G020082F01AtanP1 q11EdgeS001G020082F01AtanP2 q11EdgeS001G020082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e5e766963de2a8cd : q11EdgeS001G020082F01AtanP3 = N3.frac (11183399095314723588292251731881780210953542042094387197663089) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G020082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F01AtanP3_exact : (q11EdgeS001G020082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G020082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G020082F01AtanP3 = N3.frac (11183399095314723588292251731881780210953542042094387197663089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e5e766963de2a8cd
  have hBridge2 : q11EdgeS001G020082F01AtanP2 = N3.frac (50009120379617183803141440167087373371041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4200a5fc4b8e68cf
  have hBridge3 : q11EdgeS001G020082F01AtanDown = N3.frac (14954169673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14954169673 : Int) * (14954169673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223627190608872926929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F01AtanDown ^ 2) = (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) := pow_two q11EdgeS001G020082F01AtanDown
  have hBridge10 : (q11EdgeS001G020082F01AtanDown ^ 2) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50009120379617183803141440167087373371041 : Int) * (223627190608872926929 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (11183399095314723588292251731881780210953542042094387197663089 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F01AtanP2 * (q11EdgeS001G020082F01AtanDown ^ 2)) = N3.frac (11183399095314723588292251731881780210953542042094387197663089) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11183399095314723588292251731881780210953542042094387197663089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (11183399095314723588292251731881780210953542042094387197663089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F01AtanP2 * (q11EdgeS001G020082F01AtanDown ^ 2)) = q11EdgeS001G020082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F01AtanDown ^ 2) 2 q11EdgeS001G020082F01AtanP2 q11EdgeS001G020082F01AtanP3 q11EdgeS001G020082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_055f576957cfbb40 : q11EdgeS001G020082F01AtanP4 = N3.frac (2500912121143042741855919555205456789416076689470783732995236418113661068257423681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G020082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F01AtanP4_exact : (q11EdgeS001G020082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G020082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G020082F01AtanP4 = N3.frac (2500912121143042741855919555205456789416076689470783732995236418113661068257423681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_055f576957cfbb40
  have hBridge2 : q11EdgeS001G020082F01AtanP3 = N3.frac (11183399095314723588292251731881780210953542042094387197663089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e5e766963de2a8cd
  have hBridge3 : q11EdgeS001G020082F01AtanDown = N3.frac (14954169673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14954169673 : Int) * (14954169673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223627190608872926929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F01AtanDown ^ 2) = (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) := pow_two q11EdgeS001G020082F01AtanDown
  have hBridge10 : (q11EdgeS001G020082F01AtanDown ^ 2) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11183399095314723588292251731881780210953542042094387197663089 : Int) * (223627190608872926929 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2500912121143042741855919555205456789416076689470783732995236418113661068257423681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F01AtanP3 * (q11EdgeS001G020082F01AtanDown ^ 2)) = N3.frac (2500912121143042741855919555205456789416076689470783732995236418113661068257423681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2500912121143042741855919555205456789416076689470783732995236418113661068257423681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2500912121143042741855919555205456789416076689470783732995236418113661068257423681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F01AtanP3 * (q11EdgeS001G020082F01AtanDown ^ 2)) = q11EdgeS001G020082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F01AtanDown ^ 2) 3 q11EdgeS001G020082F01AtanP3 q11EdgeS001G020082F01AtanP4 q11EdgeS001G020082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d6b7dd5f256abb7f : q11EdgeS001G020082F01AtanP5 = N3.frac (559271951610895919603712934315409291666253244215055756033439731108793555218004702051260800283307205649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G020082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F01AtanP5_exact : (q11EdgeS001G020082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G020082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G020082F01AtanP5 = N3.frac (559271951610895919603712934315409291666253244215055756033439731108793555218004702051260800283307205649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d6b7dd5f256abb7f
  have hBridge2 : q11EdgeS001G020082F01AtanP4 = N3.frac (2500912121143042741855919555205456789416076689470783732995236418113661068257423681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_055f576957cfbb40
  have hBridge3 : q11EdgeS001G020082F01AtanDown = N3.frac (14954169673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14954169673 : Int) * (14954169673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223627190608872926929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F01AtanDown ^ 2) = (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) := pow_two q11EdgeS001G020082F01AtanDown
  have hBridge10 : (q11EdgeS001G020082F01AtanDown ^ 2) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2500912121143042741855919555205456789416076689470783732995236418113661068257423681 : Int) * (223627190608872926929 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (559271951610895919603712934315409291666253244215055756033439731108793555218004702051260800283307205649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F01AtanP4 * (q11EdgeS001G020082F01AtanDown ^ 2)) = N3.frac (559271951610895919603712934315409291666253244215055756033439731108793555218004702051260800283307205649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (559271951610895919603712934315409291666253244215055756033439731108793555218004702051260800283307205649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (559271951610895919603712934315409291666253244215055756033439731108793555218004702051260800283307205649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F01AtanP4 * (q11EdgeS001G020082F01AtanDown ^ 2)) = q11EdgeS001G020082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F01AtanDown ^ 2) 4 q11EdgeS001G020082F01AtanP4 q11EdgeS001G020082F01AtanP5 q11EdgeS001G020082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8605d1a9fec003bd : q11EdgeS001G020082F01AtanP6 = N3.frac (125068415325086178010064492164705317687733009115630934635246508407224487323442095422108992341742927969258167033582753021921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G020082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F01AtanP6_exact : (q11EdgeS001G020082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G020082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G020082F01AtanP6 = N3.frac (125068415325086178010064492164705317687733009115630934635246508407224487323442095422108992341742927969258167033582753021921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8605d1a9fec003bd
  have hBridge2 : q11EdgeS001G020082F01AtanP5 = N3.frac (559271951610895919603712934315409291666253244215055756033439731108793555218004702051260800283307205649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d6b7dd5f256abb7f
  have hBridge3 : q11EdgeS001G020082F01AtanDown = N3.frac (14954169673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14954169673 : Int) * (14954169673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223627190608872926929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F01AtanDown ^ 2) = (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanDown) := pow_two q11EdgeS001G020082F01AtanDown
  have hBridge10 : (q11EdgeS001G020082F01AtanDown ^ 2) = N3.frac (223627190608872926929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (559271951610895919603712934315409291666253244215055756033439731108793555218004702051260800283307205649 : Int) * (223627190608872926929 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (125068415325086178010064492164705317687733009115630934635246508407224487323442095422108992341742927969258167033582753021921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F01AtanP5 * (q11EdgeS001G020082F01AtanDown ^ 2)) = N3.frac (125068415325086178010064492164705317687733009115630934635246508407224487323442095422108992341742927969258167033582753021921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (125068415325086178010064492164705317687733009115630934635246508407224487323442095422108992341742927969258167033582753021921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (125068415325086178010064492164705317687733009115630934635246508407224487323442095422108992341742927969258167033582753021921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F01AtanP5 * (q11EdgeS001G020082F01AtanDown ^ 2)) = q11EdgeS001G020082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F01AtanDown ^ 2) 5 q11EdgeS001G020082F01AtanP5 q11EdgeS001G020082F01AtanP6 q11EdgeS001G020082F01AtanP5_exact hBridge19
def q11EdgeS001G020082F01AtanSeries : QI := ⟨((513262796448622843867470327221975331666775999516140417228863498601603397040401168926273330957159678099301923021323515507408588252145356347585634243427506447 : Rat) / (45045 * 2 ^ 507)), ((513262796465788269106137505571261045931967354758723153704823758794439027500844212445274111318622560130118385847261641420528838138454378660929797166528390897 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G020082F01AtanShifted : QI := ⟨((513262796448622843867470327221975331666775999516140417228863498601603397040401168926273330957159678099301923021323515507408588252145356347585634243427506447 : Rat) / (45045 * 2 ^ 507)), ((513262796465788269106137505571261045931967354758723153704823758794439027500844212445274111318622560130118385847261641420528838138454378660929797166528390897 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G020082F01AtanPositive : QI := ⟨((555673496550820308709321257364205340937379963819010597999411346804552286717521169717669324908013024325806197193717771900645533707618764943316708201715445282109464593069971 : Rat) / (859165191650390625 * 2 ^ 507)), ((555673496551147713214727352897694606551077542218182164522303028292776353197461564190012209016580337784032120344039410993640065948022619811031679465002243859785394567743597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G020082F01AtanValue : QI := ⟨((848603930077 : Rat) / 549755813888), ((424301965039 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_f3ecb0fc7ea4ceec : q11EdgeS001G020082F01AtanSeries.lo = N3.frac (513262796448622843867470327221975331666775999516140417228863498601603397040401168926273330957159678099301923021323515507408588252145356347585634243427506447) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95999ccebab30d59 : q11EdgeS001G020082F01AtanSeries.hi = N3.frac (513262796465788269106137505571261045931967354758723153704823758794439027500844212445274111318622560130118385847261641420528838138454378660929797166528390897) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F01AtanSeries_exact : atser q11EdgeS001G020082F01AtanRatio = q11EdgeS001G020082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G020082F01AtanRatio q11EdgeS001G020082F01AtanDown q11EdgeS001G020082F01AtanUp q11EdgeS001G020082F01AtanH0 q11EdgeS001G020082F01AtanP6 q11EdgeS001G020082F01AtanSeries
    q11EdgeS001G020082F01AtanDown_exact q11EdgeS001G020082F01AtanUp_exact q11EdgeS001G020082F01AtanH0_exact q11EdgeS001G020082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F01AtanDown = N3.frac (14954169673) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G020082F01AtanUp = N3.frac (29908339347) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G020082F01AtanH0 = N3.frac (8735634761219371616627054596967897825367262994947271551710253886636054697701066232186456101924301594418155031870565998357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8dafc6c0a0918d95
  have hBridge7 : q11EdgeS001G020082F01AtanP6 = N3.frac (125068415325086178010064492164705317687733009115630934635246508407224487323442095422108992341742927969258167033582753021921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8605d1a9fec003bd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (14954169673 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14954169673 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G020082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (14954169673 : Int) * (8735634761219371616627054596967897825367262994947271551710253886636054697701066232186456101924301594418155031870565998357 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (130634164420631323529481282405292575414669774366055640472681129954663269148730467469127078320742187844953520058211166513975217227261 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanH0) = N3.frac (130634164420631323529481282405292575414669774366055640472681129954663269148730467469127078320742187844953520058211166513975217227261) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14954169673 : Int) * (125068415325086178010064492164705317687733009115630934635246508407224487323442095422108992341742927969258167033582753021921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1870294303504572159309585917503582382747727449038000672983048652902455962435190725332874426977481345400103957761171577776260122401833 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanP6) = N3.frac (1870294303504572159309585917503582382747727449038000672983048652902455962435190725332874426977481345400103957761171577776260122401833) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1870294303504572159309585917503582382747727449038000672983048652902455962435190725332874426977481345400103957761171577776260122401833 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1870294303504572159309585917503582382747727449038000672983048652902455962435190725332874426977481345400103957761171577776260122401833 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanP6) / (13 : Rat)) = N3.frac (1870294303504572159309585917503582382747727449038000672983048652902455962435190725332874426977481345400103957761171577776260122401833) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((130634164420631323529481282405292575414669774366055640472681129954663269148730467469127078320742187844953520058211166513975217227261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1870294303504572159309585917503582382747727449038000672983048652902455962435190725332874426977481345400103957761171577776260122401833 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (513262796448622843867470327221975331666775999516140417228863498601603397040401168926273330957159678099301923021323515507408588252145356347585634243427506447 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanH0) - ((q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanP6) / (13 : Rat))) = N3.frac (513262796448622843867470327221975331666775999516140417228863498601603397040401168926273330957159678099301923021323515507408588252145356347585634243427506447) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((130634164420631323529481282405292575414669774366055640472681129954663269148730467469127078320742187844953520058211166513975217227261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1870294303504572159309585917503582382747727449038000672983048652902455962435190725332874426977481345400103957761171577776260122401833 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (513262796448622843880431466745262016730791429924440243141305249823436741704173696090887350776835549825858742800277461231031308679430275381575116891672209137 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanH0) + ((q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanP6) / (13 : Rat))) = N3.frac (513262796448622843880431466745262016730791429924440243141305249823436741704173696090887350776835549825858742800277461231031308679430275381575116891672209137) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29908339347 : Int) * 549755813888 - (14954169673 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G020082F01AtanUp - q11EdgeS001G020082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((513262796448622843880431466745262016730791429924440243141305249823436741704173696090887350776835549825858742800277461231031308679430275381575116891672209137 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (513262796465788269106137505571261045931967354758723153704823758794439027500844212445274111318622560130118385847261641420528838138454378660929797166528390897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanH0) + ((q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G020082F01AtanUp - q11EdgeS001G020082F01AtanDown)) = N3.frac (513262796465788269106137505571261045931967354758723153704823758794439027500844212445274111318622560130118385847261641420528838138454378660929797166528390897) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G020082F01AtanSeries.lo = N3.frac (513262796448622843867470327221975331666775999516140417228863498601603397040401168926273330957159678099301923021323515507408588252145356347585634243427506447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3ecb0fc7ea4ceec
  have hBridge52 : q11EdgeS001G020082F01AtanSeries.hi = N3.frac (513262796465788269106137505571261045931967354758723153704823758794439027500844212445274111318622560130118385847261641420528838138454378660929797166528390897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_95999ccebab30d59
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (513262796448622843867470327221975331666775999516140417228863498601603397040401168926273330957159678099301923021323515507408588252145356347585634243427506447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (513262796448622843867470327221975331666775999516140417228863498601603397040401168926273330957159678099301923021323515507408588252145356347585634243427506447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanH0) - ((q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanP6) / (13 : Rat))) = q11EdgeS001G020082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (513262796465788269106137505571261045931967354758723153704823758794439027500844212445274111318622560130118385847261641420528838138454378660929797166528390897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (513262796465788269106137505571261045931967354758723153704823758794439027500844212445274111318622560130118385847261641420528838138454378660929797166528390897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanH0) + ((q11EdgeS001G020082F01AtanDown * q11EdgeS001G020082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G020082F01AtanUp - q11EdgeS001G020082F01AtanDown)) = q11EdgeS001G020082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5b4d8c6e4f11f316 : q11EdgeS001G020082F01AtanShifted.lo = N3.frac (513262796448622843867470327221975331666775999516140417228863498601603397040401168926273330957159678099301923021323515507408588252145356347585634243427506447) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a535b47fb413d715 : q11EdgeS001G020082F01AtanShifted.hi = N3.frac (513262796465788269106137505571261045931967354758723153704823758794439027500844212445274111318622560130118385847261641420528838138454378660929797166528390897) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F01AtanShifted_exact : atanS q11EdgeS001G020082F01AtanReduced = q11EdgeS001G020082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G020082F01AtanReduced q11EdgeS001G020082F01AtanRatio q11EdgeS001G020082F01AtanIndex q11EdgeS001G020082F01AtanSeries q11EdgeS001G020082F01AtanShifted
    q11EdgeS001G020082F01AtanIndex_exact q11EdgeS001G020082F01AtanRatio_exact q11EdgeS001G020082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F01AtanSeries.lo = N3.frac (513262796448622843867470327221975331666775999516140417228863498601603397040401168926273330957159678099301923021323515507408588252145356347585634243427506447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3ecb0fc7ea4ceec
  have hBridge5 : q11EdgeS001G020082F01AtanSeries.hi = N3.frac (513262796465788269106137505571261045931967354758723153704823758794439027500844212445274111318622560130118385847261641420528838138454378660929797166528390897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_95999ccebab30d59
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (513262796448622843867470327221975331666775999516140417228863498601603397040401168926273330957159678099301923021323515507408588252145356347585634243427506447 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (513262796448622843867470327221975331666775999516140417228863498601603397040401168926273330957159678099301923021323515507408588252145356347585634243427506447 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G020082F01AtanSeries.lo) = N3.frac (513262796448622843867470327221975331666775999516140417228863498601603397040401168926273330957159678099301923021323515507408588252145356347585634243427506447) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (513262796465788269106137505571261045931967354758723153704823758794439027500844212445274111318622560130118385847261641420528838138454378660929797166528390897 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (513262796465788269106137505571261045931967354758723153704823758794439027500844212445274111318622560130118385847261641420528838138454378660929797166528390897 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G020082F01AtanSeries.hi) = N3.frac (513262796465788269106137505571261045931967354758723153704823758794439027500844212445274111318622560130118385847261641420528838138454378660929797166528390897) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G020082F01AtanShifted.lo = N3.frac (513262796448622843867470327221975331666775999516140417228863498601603397040401168926273330957159678099301923021323515507408588252145356347585634243427506447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b4d8c6e4f11f316
  have hBridge17 : q11EdgeS001G020082F01AtanShifted.hi = N3.frac (513262796465788269106137505571261045931967354758723153704823758794439027500844212445274111318622560130118385847261641420528838138454378660929797166528390897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a535b47fb413d715
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (513262796448622843867470327221975331666775999516140417228863498601603397040401168926273330957159678099301923021323515507408588252145356347585634243427506447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (513262796448622843867470327221975331666775999516140417228863498601603397040401168926273330957159678099301923021323515507408588252145356347585634243427506447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G020082F01AtanSeries.lo) = q11EdgeS001G020082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (513262796465788269106137505571261045931967354758723153704823758794439027500844212445274111318622560130118385847261641420528838138454378660929797166528390897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (513262796465788269106137505571261045931967354758723153704823758794439027500844212445274111318622560130118385847261641420528838138454378660929797166528390897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G020082F01AtanSeries.hi) = q11EdgeS001G020082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G020082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e3efba70eaa8a34a : q11EdgeS001G020082F01AtanPositive.lo = N3.frac (555673496550820308709321257364205340937379963819010597999411346804552286717521169717669324908013024325806197193717771900645533707618764943316708201715445282109464593069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0b13eb6bc0de4f1 : q11EdgeS001G020082F01AtanPositive.hi = N3.frac (555673496551147713214727352897694606551077542218182164522303028292776353197461564190012209016580337784032120344039410993640065948022619811031679465002243859785394567743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F01AtanPositive_exact : atanP q11EdgeS001G020082F01AtanMagnitude = q11EdgeS001G020082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G020082F01AtanMagnitude q11EdgeS001G020082F01AtanReduced q11EdgeS001G020082F01AtanShifted q11EdgeS001G020082F01AtanPositive
    q11EdgeS001G020082F01AtanReduced_exact q11EdgeS001G020082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F01AtanMagnitude = N3.frac (19546553041424997380741) (531695096850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt7 : (1 : Int) * 531695096850000000000 < (19546553041424997380741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19014857944574997380740 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G020082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G020082F01AtanShifted.lo = N3.frac (513262796448622843867470327221975331666775999516140417228863498601603397040401168926273330957159678099301923021323515507408588252145356347585634243427506447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b4d8c6e4f11f316
  have hBridge24 : q11EdgeS001G020082F01AtanShifted.hi = N3.frac (513262796465788269106137505571261045931967354758723153704823758794439027500844212445274111318622560130118385847261641420528838138454378660929797166528390897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a535b47fb413d715
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (513262796465788269106137505571261045931967354758723153704823758794439027500844212445274111318622560130118385847261641420528838138454378660929797166528390897 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (555673496550820308709321257364205340937379963819010597999411346804552286717521169717669324908013024325806197193717771900645533707618764943316708201715445282109464593069971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082F01AtanShifted.hi) = N3.frac (555673496550820308709321257364205340937379963819010597999411346804552286717521169717669324908013024325806197193717771900645533707618764943316708201715445282109464593069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (513262796448622843867470327221975331666775999516140417228863498601603397040401168926273330957159678099301923021323515507408588252145356347585634243427506447 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (555673496551147713214727352897694606551077542218182164522303028292776353197461564190012209016580337784032120344039410993640065948022619811031679465002243859785394567743597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082F01AtanShifted.lo) = N3.frac (555673496551147713214727352897694606551077542218182164522303028292776353197461564190012209016580337784032120344039410993640065948022619811031679465002243859785394567743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G020082F01AtanPositive.lo = N3.frac (555673496550820308709321257364205340937379963819010597999411346804552286717521169717669324908013024325806197193717771900645533707618764943316708201715445282109464593069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e3efba70eaa8a34a
  have hBridge46 : q11EdgeS001G020082F01AtanPositive.hi = N3.frac (555673496551147713214727352897694606551077542218182164522303028292776353197461564190012209016580337784032120344039410993640065948022619811031679465002243859785394567743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0b13eb6bc0de4f1
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (555673496550820308709321257364205340937379963819010597999411346804552286717521169717669324908013024325806197193717771900645533707618764943316708201715445282109464593069971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (555673496550820308709321257364205340937379963819010597999411346804552286717521169717669324908013024325806197193717771900645533707618764943316708201715445282109464593069971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082F01AtanShifted.hi) = q11EdgeS001G020082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (555673496551147713214727352897694606551077542218182164522303028292776353197461564190012209016580337784032120344039410993640065948022619811031679465002243859785394567743597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (555673496551147713214727352897694606551077542218182164522303028292776353197461564190012209016580337784032120344039410993640065948022619811031679465002243859785394567743597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082F01AtanShifted.lo) = q11EdgeS001G020082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G020082F01AtanValue_exact : atanI q11EdgeS001G020082F01AtanArgument = q11EdgeS001G020082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G020082F01AtanArgument q11EdgeS001G020082F01AtanMagnitude q11EdgeS001G020082F01AtanPositive q11EdgeS001G020082F01AtanValue
    q11EdgeS001G020082F01AtanMagnitude_exact q11EdgeS001G020082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F01AtanArgument = N3.frac (19546553041424997380741) (531695096850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt7 : (0 : Int) * 531695096850000000000 ≤ (19546553041424997380741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19546553041424997380741 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G020082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082F01AtanPositive.lo = N3.frac (555673496550820308709321257364205340937379963819010597999411346804552286717521169717669324908013024325806197193717771900645533707618764943316708201715445282109464593069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e3efba70eaa8a34a
  have hBridge10 : q11EdgeS001G020082F01AtanPositive.hi = N3.frac (555673496551147713214727352897694606551077542218182164522303028292776353197461564190012209016580337784032120344039410993640065948022619811031679465002243859785394567743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0b13eb6bc0de4f1
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1697207860154 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (555673496550820308709321257364205340937379963819010597999411346804552286717521169717669324908013024325806197193717771900645533707618764943316708201715445282109464593069971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 201518933340222050266987583346278672921933801987153974769153060258372132209332983149646373840601930487407508029471578657950702851487767778833655485656145742201263275114496 rfl
  have hInt13 : (555673496550820308709321257364205340937379963819010597999411346804552286717521169717669324908013024325806197193717771900645533707618764943316708201715445282109464593069971 : Int) * 1099511627776 < ((1697207860154 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 158466125089176657093227577526766258258726942553885706486400796372219534927016053287650748495385258865282166498179650342562459553564496698918257417819054257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G020082F01AtanPositive.lo) = N3.frac (1697207860154) 1099511627776 := root129_rdn_cert (1697207860154 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1697207860156 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (555673496551147713214727352897694606551077542218182164522303028292776353197461564190012209016580337784032120344039410993640065948022619811031679465002243859785394567743597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 201518935591075634846117978412681769603778454926615373160568714405082042814261065333718779225831281305145170596634731571592161672984706602612714654484287210190240871350271 rfl
  have hInt17 : (555673496551147713214727352897694606551077542218182164522303028292776353197461564190012209016580337784032120344039410993640065948022619811031679465002243859785394567743597 : Int) * 1099511627776 ≤ (1697207860156 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 158466122838323072514097182460363161576882289614424308094985142225509624322087971103578343110155908047544503931016497428921000732067557875139198248990912789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G020082F01AtanPositive.hi) = N3.frac (1697207860156) 1099511627776 := root129_rup_cert (1697207860156 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G020082F01AtanValue.lo = N3.frac (848603930077) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G020082F01AtanValue.hi = N3.frac (424301965039) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1697207860154 : Int) * 549755813888 = (848603930077 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G020082F01AtanPositive.lo) = q11EdgeS001G020082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1697207860156 : Int) * 274877906944 = (424301965039 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G020082F01AtanPositive.hi) = q11EdgeS001G020082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G020082F01 : EV := ⟨⟨((865462276101 : Rat) / 549755813888), ((1730924552207 : Rat) / 1099511627776)⟩, ⟨((2994139185355 : Rat) / 2199023255552), ((2994139185357 : Rat) / 2199023255552)⟩, ⟨((848603930077 : Rat) / 549755813888), ((424301965039 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G020082F01AtU_exact : edge q11EdgeS001G020082F01U q11EdgeS001G020082Y = q11EdgeS001G020082F01 := by
  refine q11Edge082_exact q11EdgeS001G020082F01U q11EdgeS001G020082Y q11EdgeS001G020082F01LogArgument q11EdgeS001G020082F01AtanArgument q11EdgeS001G020082F01LogValue q11EdgeS001G020082F01AtanValue q11EdgeS001G020082F01
    q11EdgeS001G020082F01LogArgument_exact q11EdgeS001G020082F01AtanArgument_exact q11EdgeS001G020082F01LogValue_exact q11EdgeS001G020082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F01U = N3.frac (19546553041424997380741) (5010781627963400045000) := rfl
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
  have hInt18 : (0 : Int) * 5010781627963400045000 ≤ (19546553041424997380741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19546553041424997380741 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G020082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002156325592680009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002156325592680008 rfl
  have hInt22 : (0 : Int) * 1002156325592680009 ≤ (106339019370000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106339019370000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G020082F01LogValue.lo = N3.frac (2994139185355) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G020082F01LogValue.hi = N3.frac (2994139185357) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2994139185355 : Int) * (2199023255552 : Int) = (2994139185355 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F01LogValue.lo) = N3.frac (2994139185355) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2994139185357 : Int) * (2199023255552 : Int) = (2994139185357 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F01LogValue.hi) = N3.frac (2994139185357) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G020082F01AtanValue.lo = N3.frac (848603930077) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G020082F01AtanValue.hi = N3.frac (424301965039) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2994139185355 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (795115929803 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F01LogValue.lo) - (1 : Rat)) = N3.frac (795115929803) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19546553041424997380741 : Int) * (795115929803 : Int) * (11018825328384226446458843299840000 : Int) = (15541775695976294368474719820124023 : Int) * 5010781627963400045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F01LogValue.lo) - (1 : Rat))) = N3.frac (15541775695976294368474719820124023) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4304228643900088455647985664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (106339019370000000 : Int) * (848603930077 : Int) * (4304228643900088455647985664 : Int) = (704997732483720535871015625 : Int) * 1002156325592680009 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G020082Y * q11EdgeS001G020082F01AtanValue.lo) = N3.frac (704997732483720535871015625) (4304228643900088455647985664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4304228643900088455647985664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15541775695976294368474719820124023 : Int) * 4304228643900088455647985664 + (704997732483720535871015625 : Int) * 11018825328384226446458843299840000) * (11018825328384226446458843299840000 : Int) = (17346569891134618940304519820124023 : Int) * 11018825328384226446458843299840000 * 4304228643900088455647985664 := rfl
  have hBridge57 : ((q11EdgeS001G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F01AtanValue.lo)) = N3.frac (17346569891134618940304519820124023) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2994139185357 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (795115929805 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F01LogValue.hi) - (1 : Rat)) = N3.frac (795115929805) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2203765065676845289291768659968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19546553041424997380741 : Int) * (795115929805 : Int) * (2203765065676845289291768659968000 : Int) = (3108355139203077494911513962977101 : Int) * 5010781627963400045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F01LogValue.hi) - (1 : Rat))) = N3.frac (3108355139203077494911513962977101) (2203765065676845289291768659968000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152114321950044227823992832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (106339019370000000 : Int) * (424301965039 : Int) * (2152114321950044227823992832 : Int) = (352498866242275654729921875 : Int) * 1002156325592680009 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G020082Y * q11EdgeS001G020082F01AtanValue.hi) = N3.frac (352498866242275654729921875) (2152114321950044227823992832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2203765065676845289291768659968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152114321950044227823992832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2203765065676845289291768659968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3108355139203077494911513962977101 : Int) * 2152114321950044227823992832 + (352498866242275654729921875 : Int) * 2203765065676845289291768659968000) * (2203765065676845289291768659968000 : Int) = (3469313978235167765354953962977101 : Int) * 2203765065676845289291768659968000 * 2152114321950044227823992832 := rfl
  have hBridge77 : ((q11EdgeS001G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F01AtanValue.hi)) = N3.frac (3469313978235167765354953962977101) (2203765065676845289291768659968000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11018825328384226446458843299840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1730924552202 : Int) * 11018825328384226446458843299840000 ≤ (17346569891134618940304519820124023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6053220562763693156179232683982848 rfl
  have hInt80 : (17346569891134618940304519820124023 : Int) * 1099511627776 < ((1730924552202 : Int)+1) * 11018825328384226446458843299840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4965604765620533290279610615857151 rfl
  have hBridge81 : (rdn ((q11EdgeS001G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F01AtanValue.lo))) = N3.frac (1730924552202) 1099511627776 := root129_rdn_cert (1730924552202 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2203765065676845289291768659968000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1730924552207 : Int)-1) * 2203765065676845289291768659968000 < (3469313978235167765354953962977101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1459932743774655621639281234149375 rfl
  have hInt84 : (3469313978235167765354953962977101 : Int) * 1099511627776 ≤ (1730924552207 : Int) * 2203765065676845289291768659968000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 743832321902189667652487425818624 rfl
  have hBridge85 : (rup ((q11EdgeS001G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F01AtanValue.hi))) = N3.frac (1730924552207) 1099511627776 := root129_rup_cert (1730924552207 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G020082F01.g.lo = N3.frac (865462276101) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1730924552202 : Int) * 549755813888 = (865462276101 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F01AtanValue.lo))) = q11EdgeS001G020082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G020082F01.g.hi = N3.frac (1730924552207) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1730924552207 : Int) * 1099511627776 = (1730924552207 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F01AtanValue.hi))) = q11EdgeS001G020082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G020082F01.l.lo = N3.frac (2994139185355) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2994139185355 : Int) * 2199023255552 = (2994139185355 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F01LogValue.lo) = q11EdgeS001G020082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G020082F01.l.hi = N3.frac (2994139185357) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2994139185357 : Int) * 2199023255552 = (2994139185357 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F01LogValue.hi) = q11EdgeS001G020082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G020082F01.a.lo = N3.frac (848603930077) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (848603930077 : Int) * 549755813888 = (848603930077 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G020082F01AtanValue.lo = q11EdgeS001G020082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G020082F01.a.hi = N3.frac (424301965039) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (424301965039 : Int) * 274877906944 = (424301965039 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G020082F01AtanValue.hi = q11EdgeS001G020082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G020082F01_exact : edge (q11EdgeS001G020082X + frequencyEdge 1) q11EdgeS001G020082Y = q11EdgeS001G020082F01 := by
  rw [q11EdgeS001G020082F01U_exact]
  exact q11EdgeS001G020082F01AtU_exact

end Li2Lean.P0.Q11Data
end
